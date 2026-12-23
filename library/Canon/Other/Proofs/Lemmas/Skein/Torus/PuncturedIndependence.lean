import Canon.Other.Proofs.Lemmas.LinearAlgebra.TriangularBasis
import Canon.Other.Proofs.Lemmas.Skein.LaminationTriangular
import Canon.Other.Proofs.Lemmas.Skein.Torus.Assembly
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedDiagrams

/-!
# Independence of the threaded lines of the punctured torus

If the multicurves form a basis of the skein algebra of the punctured torus, then the products of a
power of the peripheral loop with nothing or with a threaded line, one for each pair of integers up
to sign, are independent: each is the class of a diagram of loops and parallel lines plus classes
of such diagrams with fewer lines, and these diagrams are pairwise non-isotopic.
-/

noncomputable section

open scoped Manifold ContDiff
open Polynomial

namespace Canon.Skein.Torus

open Vacuum (Half)

variable {R : Type*} [CommRing R]

/-- The number of lines of an index. -/
def lineCount : Option Half × ℕ → ℕ
  | (none, _) => 0
  | (some v, _) => Int.gcd v.1.1 v.1.2

/-- A pair from one half of the plane is a positive multiple of a primitive pair. -/
lemma gcd_pos_of_half (v : Half) : 0 < Int.gcd v.1.1 v.1.2 := by
  refine Nat.pos_of_ne_zero fun h => ?_
  obtain ⟨h1, h2⟩ := Int.gcd_eq_zero_iff.1 h
  rcases v.2 with h' | ⟨-, h'⟩ <;> omega

/-- The primitive pair in the direction of a pair. -/
lemma isCoprime_div_gcd (v : Half) :
    IsCoprime (v.1.1 / Int.gcd v.1.1 v.1.2) (v.1.2 / Int.gcd v.1.1 v.1.2) :=
  Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_div_gcd_div_gcd (gcd_pos_of_half v))

/-- The lattice diagram of an index. -/
def indexDiagram : Option Half × ℕ → SimpleDiagram ((𝓡 1).prod (𝓡 1)) punctured
  | (none, k) => latticeDiagram (isCoprime_one_left (x := (0 : ℤ))) k 0
  | (some v, k) => latticeDiagram (isCoprime_div_gcd v) k (Int.gcd v.1.1 v.1.2)

/-- Isotopic index diagrams have the same index. -/
theorem indexDiagram_injective {a b : Option Half × ℕ}
    (h : Multicurve.mk (indexDiagram a) = Multicurve.mk (indexDiagram b)) : a = b := by
  have hi : (indexDiagram a).IsIsotopic (indexDiagram b) :=
    SimpleDiagram.isIsotopic_equivalence.eqvGen_iff.1 (Quot.eqvGen_exact h)
  obtain ⟨_ | v, k⟩ := a <;> obtain ⟨_ | v', k'⟩ := b <;>
    obtain ⟨hk, hn, ho⟩ := latticeDiagram_rigid _ _ hi <;> subst hk
  · rfl
  · exact absurd hn.symm (gcd_pos_of_half v').ne'
  · exact absurd hn (gcd_pos_of_half v).ne'
  · have e := fun w : Half => (Int.ediv_mul_cancel (Int.gcd_dvd_left w.1.1 w.1.2)).symm
    have e' := fun w : Half => (Int.ediv_mul_cancel (Int.gcd_dvd_right w.1.1 w.1.2)).symm
    refine Prod.ext (congrArg some (Subtype.ext ?_)) rfl
    rcases ho with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd h0 (gcd_pos_of_half v).ne'
    · exact Prod.ext (by rw [e v, e v', h1, hn]) (by rw [e' v, e' v', h2, hn])
    · have f1 : v'.1.1 = -v.1.1 := by rw [e v, e v', h1, hn, neg_mul]
      have f2 : v'.1.2 = -v.1.2 := by rw [e' v, e' v', h2, hn, neg_mul]
      rcases v.2 with p | ⟨p, p'⟩ <;> rcases v'.2 with p'' | ⟨p'', p'''⟩ <;> omega

/-- Equal slopes have equal standard lines. -/
lemma puncturedLine_congr {p q p' q' : ℤ} (h : IsCoprime p q) (h' : IsCoprime p' q') (hp : p = p')
    (hq : q = q') : puncturedLine p q h = puncturedLine p' q' h' := by
  subst hp hq
  rfl

/-- The class of the diagram of an index. -/
lemma mk_indexDiagram_some (A : Rˣ) (k : ℕ) (v : Half) :
    SkeinAlgebra.mk puncturedOrientation R A (indexDiagram (some v, k)).flatLift =
      SkeinAlgebra.mk puncturedOrientation R A boundaryLoop.flatLift ^ k *
        SkeinAlgebra.mk puncturedOrientation R A
          (puncturedLine _ _ (isCoprime_div_gcd v)).flatLift ^ Int.gcd v.1.1 v.1.2 :=
  mk_latticeDiagram A _ k _

/-- The class of the diagram of an index without lines. -/
lemma mk_indexDiagram_none (A : Rˣ) (k : ℕ) :
    SkeinAlgebra.mk puncturedOrientation R A (indexDiagram (none, k)).flatLift =
      SkeinAlgebra.mk puncturedOrientation R A boundaryLoop.flatLift ^ k := by
  rw [show indexDiagram (none, k) = latticeDiagram (isCoprime_one_left (x := (0 : ℤ))) k 0 from rfl,
    mk_latticeDiagram, pow_zero, mul_one]

/-- A threaded line times loops is the class of its diagram up to diagrams with fewer lines. -/
theorem peripheralFamily_sub_mem (A : Rˣ) (a : Option Half × ℕ) :
    peripheralFamily A a - SkeinAlgebra.mk puncturedOrientation R A (indexDiagram a).flatLift ∈
      Submodule.span R
        ((fun c => SkeinAlgebra.mk puncturedOrientation R A (indexDiagram c).flatLift)
        '' {c | lineCount c < lineCount a}) := by
  obtain ⟨_ | v, k⟩ := a
  · rw [mk_indexDiagram_none]
    simp [peripheralFamily, puncturedFamily, puncturedClass]
  set g := Int.gcd v.1.1 v.1.2 with hg
  have hg0 : 0 < g := gcd_pos_of_half v
  set d := SkeinAlgebra.mk puncturedOrientation R A boundaryLoop.flatLift
  set ℓ := SkeinAlgebra.mk puncturedOrientation R A
    (puncturedLine _ _ (isCoprime_div_gcd v)).flatLift with hℓ
  obtain ⟨hdeg, hcoeff⟩ := MarkedSurface.chebyshevC_monic_natDegree hg0
  set P : R[X] := Chebyshev.C R (g : ℤ) with hP
  have hmap : P = (Chebyshev.C ℤ (g : ℤ)).map (Int.castRingHom R) := (Chebyshev.map_C _ _).symm
  have hd : P.natDegree < g + 1 := by
    rw [hmap]; exact Nat.lt_succ_of_le (natDegree_map_le.trans hdeg)
  have hc : P.coeff g = 1 := by rw [hmap, coeff_map, hcoeff]; simp
  have hthr : puncturedThreaded A v.1.1 v.1.2 = aeval ℓ P := by
    rw [puncturedThreaded, dif_neg hg0.ne']
  rw [mk_indexDiagram_some]
  show d ^ k * puncturedThreaded A v.1.1 v.1.2 - d ^ k * ℓ ^ g ∈ _
  rw [hthr, aeval_eq_sum_range' hd, Finset.sum_range_succ, hc, one_smul, mul_add,
    add_sub_cancel_right, Finset.mul_sum]
  refine Submodule.sum_mem _ fun j hj => ?_
  rw [mul_smul_comm]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have hjg : j < g := Finset.mem_range.1 hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact ⟨(none, k), hg0, (mk_indexDiagram_none A k).trans (by rw [pow_zero, mul_one])⟩
  -- `j` lines of the slope of `v`
  set p := v.1.1 / (g : ℤ) with hp
  set q := v.1.2 / (g : ℤ) with hq
  have e1 : p * g = v.1.1 := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have e2 : q * g = v.1.2 := Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)
  have hj' : (0 : ℤ) < j := by exact_mod_cast hj0
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg0
  have hw : 0 < (j : ℤ) * p ∨ (j : ℤ) * p = 0 ∧ 0 < (j : ℤ) * q := by
    rcases v.2 with h | ⟨h, h'⟩
    · exact .inl (mul_pos hj' (pos_of_mul_pos_left (e1.symm ▸ h) hg'.le))
    · have : p = 0 := by
        rw [← e1] at h
        exact (mul_eq_zero.1 h).resolve_right hg'.ne'
      exact .inr ⟨by simp [this], mul_pos hj' (pos_of_mul_pos_left (e2.symm ▸ h') hg'.le)⟩
  let w : Half := ⟨((j : ℤ) * p, (j : ℤ) * q), hw⟩
  have hgw : Int.gcd w.1.1 w.1.2 = j := by
    show Int.gcd ((j : ℤ) * p) ((j : ℤ) * q) = j
    rw [Int.gcd_mul_left, Int.isCoprime_iff_gcd_eq_one.1 (isCoprime_div_gcd v), mul_one,
      Int.natAbs_natCast]
  have hd1 : w.1.1 / (Int.gcd w.1.1 w.1.2 : ℤ) = p := by
    rw [hgw]; exact Int.mul_ediv_cancel_left _ hj'.ne'
  have hd2 : w.1.2 / (Int.gcd w.1.1 w.1.2 : ℤ) = q := by
    rw [hgw]; exact Int.mul_ediv_cancel_left _ hj'.ne'
  refine ⟨(some w, k), (show Int.gcd w.1.1 w.1.2 < g from hgw.symm ▸ hjg), ?_⟩
  refine (mk_indexDiagram_some A k w).trans ?_
  rw [puncturedLine_congr (isCoprime_div_gcd w) (isCoprime_div_gcd v) hd1 hd2, hgw]

/-- Given a basis of multicurves, the powers of the loop times threaded lines are independent. -/
theorem linearIndependent_peripheralFamily (A : Rˣ)
    (b : Module.Basis (Multicurve ((𝓡 1).prod (𝓡 1)) punctured) R
      (SkeinAlgebra puncturedOrientation R A))
    (hb : ∀ D : SimpleDiagram ((𝓡 1).prod (𝓡 1)) punctured,
      b (Multicurve.mk D) = SkeinAlgebra.mk puncturedOrientation R A D.flatLift) :
    LinearIndependent R (peripheralFamily A) := by
  let m : Option Half × ℕ → Multicurve ((𝓡 1).prod (𝓡 1)) punctured :=
    fun a => Multicurve.mk (indexDiagram a)
  have hm : Function.Injective m := fun _ _ => indexDiagram_injective
  have hw := b.linearIndependent_of_sub_mem_span (Function.extend m lineCount 0)
    (w := Function.extend m (peripheralFamily A) b) fun x => by
      by_cases hx : ∃ a, m a = x
      · obtain ⟨a, rfl⟩ := hx
        rw [hm.extend_apply, hm.extend_apply, hb]
        refine Submodule.span_mono ?_ (peripheralFamily_sub_mem A a)
        rintro _ ⟨c, hc, rfl⟩
        exact ⟨m c, (show Function.extend m lineCount 0 (m c) < lineCount a by
          rw [hm.extend_apply]; exact hc), hb _⟩
      · rw [show Function.extend m (peripheralFamily A) b x = b x from
          Function.extend_apply' _ _ _ hx, sub_self]
        exact zero_mem _
  have h := hw.comp m hm
  rwa [Function.extend_comp hm] at h

end Canon.Skein.Torus
