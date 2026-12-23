/-
Krammer's representation of the braid group as a representation of the Birman–Wenzl–Murakami
algebra.
-/
import Canon.Lemmas.Links2.BMW.Krammer
import Canon.Published2.BMW.KrammerParameters

/-!
# Krammer's representation of the Birman–Wenzl–Murakami algebra

After a change of the parameters, Krammer's representation of the braid group factors through the
algebra of Birman and Wenzl.

## Main definitions

* `Published2.BMW.krammerRep`: the representation of the algebra.
-/

namespace Published2.BMW

variable {R : Type*} [CommRing R]

/-- The pairs `(j, k)` with `j < k < n`, counted from the other end: `(j, k)` is exchanged with
`(n - 1 - k, n - 1 - j)`. -/
def revPair (n : ℕ) : Equiv.Perm {p : Fin n × Fin n // p.1 < p.2} :=
  Function.Involutive.toPerm (fun p => ⟨(p.1.2.rev, p.1.1.rev), Fin.rev_lt_rev.2 p.2⟩)
    fun p => by simp

/-- Krammer's representation as a representation of the Birman–Wenzl–Murakami algebra on `n` strands
by matrices, whose rows and columns are the pairs `(j, k)` with `j < k < n`: the crossing `g i` acts
by `κ` times the matrix of the braid generator `σ i`. This matrix is that of Bigelow for the
parameters `q` and `-t`, with the strands counted from the other end.

See more: zinno-krammer-representation p.14 -/
noncomputable def krammerRep {κ q t l m : Rˣ} (h : KrammerParameters κ q t l m) (n : ℕ) :
    BMWAlgebraB R l m n →ₐ[R]
      Matrix {p : Fin n × Fin n // p.1 < p.2} {p : Fin n × Fin n // p.1 < p.2} R :=
  have hl : l⁻¹ = -(κ * -t * q ^ 2) := by rw [h.l_inv_eq, mul_neg, neg_mul, neg_neg]
  (Matrix.reindexAlgEquiv R R (revPair n)).toAlgHom.comp <|
    BMWAlgebraB.liftCrossings l m (fun i => κ • LawrenceKrammer.genUnit q (-t) n i.rev)
      (fun i j hij => (Krammer.g_braid j.rev i.rev (Krammer.val_rev hij)).symm)
      (fun i => Krammer.g_mul_e h.q_eq h.m_eq hl i.rev)
      (fun i j hij => Krammer.e_g_e h.q_eq h.m_eq hl i.rev j.rev (Krammer.val_rev_or hij))
      (fun i j hij => Krammer.e_g_inv_e h.q_eq h.m_eq hl i.rev j.rev (Krammer.val_rev_or hij))
      fun i j hij => (Krammer.g_comm j.rev i.rev (Krammer.val_rev_le hij)).symm

end Published2.BMW
