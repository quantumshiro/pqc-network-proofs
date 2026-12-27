module

public import NetworkPQC.SSH.Negotiation
public import NetworkPQC.PQC.Signature

@[expose] public section

/-!
# SSH hybrid key exchange payloads

SSH_MSG_KEX_HYBRID_INIT and REPLY in RFC 10042, and the ECDH
counterparts in RFCs 5656, 8731 and 9941. Model uncompressed NIST
points, ordinary host keys and no certificates. Sizes are uncompressed
SSH payloads before packet framing, padding and integrity protection.
-/

namespace NetworkPQC.SSH.Algorithms

/-- Each constructor denotes one exact SSH name. -/
inductive Method where
  | base (k : Kex)
  | mlkem768nistp256
  | mlkem1024nistp384
  | sntrupOpenSSH
  deriving DecidableEq, Repr

/-- Correlated withdrawal of the post-quantum component only. -/
inductive Group where
  | classical | mlkem | sntrup
  deriving DecidableEq, Repr

/-- Client-to-server and server-to-client octet counts, respectively. -/
structure Lengths where
  init : Nat
  reply : Nat
  deriving DecidableEq, Repr

def Method.all : List Method :=
  [.base .curve25519,.base .mlkem768x25519,.mlkem768nistp256,.mlkem1024nistp384,
   .base .sntrup761x25519,.sntrupOpenSSH]

def Method.name : Method → String
  | .base .curve25519 => "curve25519-sha256"
  | .base .mlkem768x25519 => "mlkem768x25519-sha256"
  | .mlkem768nistp256 => "mlkem768nistp256-sha256"
  | .mlkem1024nistp384 => "mlkem1024nistp384-sha384"
  | .base .sntrup761x25519 => "sntrup761x25519-sha512"
  | .sntrupOpenSSH => "sntrup761x25519-sha512@openssh.com"

theorem Method.parse_name (m : Method) :
    all.find? (fun x => x.name == m.name) = some m := by
  rcases m with (_|_|_)|_|_|_ <;> decide +kernel

def Method.group : Method → Group
  | .base .curve25519 => .classical
  | .base .sntrup761x25519 | .sntrupOpenSSH => .sntrup
  | .base .mlkem768x25519 | .mlkem768nistp256 | .mlkem1024nistp384 => .mlkem

def Method.hybrid (m : Method) := decide (m.group ≠ .classical)

theorem Method.base_hybrid (k : Kex) : (base k).hybrid = k.hybrid := by cases k <;> rfl

/-- Contents of C_INIT and S_REPLY or Q_C and Q_S, before SSH string lengths. -/
def Method.fields : Method → Lengths
  | .base .curve25519 => ⟨32,32⟩
  | .base .mlkem768x25519 => ⟨1184+32,1088+32⟩
  | .mlkem768nistp256 => ⟨1184+65,1088+65⟩
  | .mlkem1024nistp384 => ⟨1568+97,1568+97⟩
  | .base .sntrup761x25519 | .sntrupOpenSSH => ⟨1158+32,1039+32⟩

def hostName : Host → String
  | .ed25519 => "ssh-ed25519"
  | .mldsa44Ed25519 => "ssh-mldsa44-ed25519"

def sshString (size : Nat) := 4 + size

/-- Inside K_S and the signature, each algorithm label and each combined
object has its own string length (RFC 8709 and composite-sigs-04). -/
def hostBlob (h : Host) : Nat :=
  sshString (hostName h).utf8ByteSize +
    sshString (32 + if h.composite then PQC.Sig.ml44.pkBytes else 0)

def signatureBlob (h : Host) : Nat :=
  sshString (hostName h).utf8ByteSize +
    sshString (64 + if h.composite then PQC.Sig.ml44.bytes else 0)

def Method.payload (m : Method) (h : Host) : Lengths :=
  ⟨1 + sshString m.fields.init,
    1 + sshString (hostBlob h) + sshString m.fields.reply + sshString (signatureBlob h)⟩

theorem composite_cost (m : Method) :
    (m.payload .mldsa44Ed25519).init = (m.payload .ed25519).init ∧
    (m.payload .mldsa44Ed25519).reply = (m.payload .ed25519).reply + 3748 := by
  rcases m with (_|_|_)|_|_|_ <;> decide +kernel

theorem payload_table :
    Method.all.map (·.payload .mldsa44Ed25519) =
      [⟨37,3927⟩,⟨1221,5015⟩,⟨1254,5048⟩,⟨1670,5560⟩,⟨1195,4966⟩,⟨1195,4966⟩] := by
  decide +kernel

/-- RFC 4253 §6.1 defines minimum processing support, not a protocol
maximum. Packet totals also require a separate framing bound. -/
theorem standard_envelope (m : Method) (h : Host) (overhead : Lengths)
    (init : overhead.init ≤ 2232) (reply : overhead.reply ≤ 2232) :
    let size := m.payload h
    size.init ≤ 32768 ∧ size.reply ≤ 32768 ∧
    size.init + overhead.init ≤ 35000 ∧ size.reply + overhead.reply ≤ 35000 := by
  have small : (m.payload h).init ≤ 32768 ∧ (m.payload h).reply ≤ 32768 := by
    rcases m with (_|_|_)|_|_|_ <;> cases h <;> decide +kernel
  exact ⟨small.1,small.2,Nat.add_le_add small.1 init,Nat.add_le_add small.2 reply⟩

end NetworkPQC.SSH.Algorithms
