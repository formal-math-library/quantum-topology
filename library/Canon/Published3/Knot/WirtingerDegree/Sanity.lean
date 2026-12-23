/-
Tests for the degree on the link group.
-/
import Canon.Alexander.GroupRing
import Canon.Published3.Knot.Wirtinger.Sanity
import Canon.Published3.Knot.WirtingerDegree

namespace Published3.Wirtinger

open Diagram Diagram.Example Multiplicative

variable {D : PD}

/-- Every meridian has degree one. -/
theorem degree_meridian (o : D.Orientation) (a : Arc D) : degree o (meridian o a) = ofAdd 1 :=
  congrFun (congrArg Subtype.val ((homEquiv (Multiplicative ℤ) o).apply_symm_apply _)) a

/-- The degree is the only homomorphism with value `t` on every meridian. -/
theorem eq_degree {o : D.Orientation} {f : LinkGroup D o →* Multiplicative ℤ}
    (h : ∀ a, f (meridian o a) = ofAdd 1) : f = degree o :=
  hom_ext fun a => (h a).trans (degree_meridian o a).symm

/-- For a knot the degree is an abelianisation of the knot group. -/
theorem isAbelianizationMap_degree (o : D.Orientation) (h : D.numComponentsB = 1) :
    Alexander.IsAbelianizationMap (degree o) := by
  obtain ⟨e, he⟩ := exists_abelianization_equiv_int o h
  have hd : (e : Abelianization (LinkGroup D o) →* Multiplicative ℤ).comp Abelianization.of =
      degree o := eq_degree he
  rw [← hd]
  refine ⟨e.surjective.comp (QuotientGroup.mk'_surjective _), ?_⟩
  ext x
  rw [MonoidHom.mem_ker]
  show e (Abelianization.of x) = 1 ↔ _
  rw [map_eq_one_iff e e.injective, ← MonoidHom.mem_ker, Abelianization.ker_of]

/-- For the unlink with two components the degree is not an abelianisation: the quotient of two
meridians has degree zero and is no product of commutators. -/
theorem not_isAbelianizationMap_degree_unlink (o : (unlink 2).Orientation) :
    ¬ Alexander.IsAbelianizationMap (degree o) := by
  rintro ⟨-, h⟩
  let x : Arc (unlink 2) → Multiplicative ℤ := Sum.elim (fun _ => 1) fun k => ofAdd (k.val : ℤ)
  have hx : IsLabelling o x := fun d _ _ => mul_comm _ _
  let a : Arc (unlink 2) := loopArc (0 : Fin 2)
  let b : Arc (unlink 2) := loopArc (1 : Fin 2)
  have h1 : meridian o b * (meridian o a)⁻¹ ∈ (degree o).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, degree_meridian, degree_meridian, mul_inv_cancel]
  rw [h] at h1
  have h2 := Abelianization.commutator_subset_ker (homOf hx) h1
  rw [MonoidHom.mem_ker, map_mul, map_inv, homOf_meridian, homOf_meridian] at h2
  exact absurd (congrArg toAdd h2) (by decide)

end Published3.Wirtinger
