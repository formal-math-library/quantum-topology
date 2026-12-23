import Canon.Other.Proofs.Lemmas.Manifold.SmoothDisc.Circle
import Canon.Other.Proofs.Lemmas.QuantumGroup.CoordinateSL2.Basis
import Canon.Other.Proofs.Lemmas.Skein.Bigon.CanonicalBasis
import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.Character

/-!
# The matrix entries as values on the bigon

Over two elements at `u = 1` put a matrix exchanging the two signs on the left edge of the bigon
and the generic matrix of determinant one on the right edge. The resulting character of the bigon
algebra sends the four arcs to the four entries, so it carries `B_can` onto Kashiwara's basis and
`B_can` is linearly independent.
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon.Skein

open SmoothDisc

namespace Bigon

lemma clamp_mem_marked {z : SmoothDisc}
    (hz : z.val = Canon.planePoint 0 1 ∨ z.val = Canon.planePoint 0 (-1)) : z ∈ bigon.marked := by
  classical
  show z ∈ ({clamp (Canon.planePoint 0 1), clamp (Canon.planePoint 0 (-1))} : Finset SmoothDisc)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rwa [← val_injective.eq_iff, ← val_injective.eq_iff,
    Bigon.val_clamp_planePoint (a := 0) (b := 1) (by norm_num),
    Bigon.val_clamp_planePoint (a := 0) (b := -1) (by norm_num)]

/-- The boundary of the bigon does not meet the vertical diameter. -/
lemma val_zero_ne_zero {p : bigon.punctured} (hp : (𝓡∂ 2).IsBoundaryPoint p) :
    SmoothDisc.val p.1 0 ≠ 0 := fun h0 => by
  have hb : ‖SmoothDisc.val p.1‖ = 1 := SmoothDisc.mem_boundary_iff.1
    ((ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val (x := p)).1 hp)
  rw [norm_eq_one_iff (p.1 : SmoothDisc), h0] at hb
  refine p.2 (clamp_mem_marked (z := p.1) ?_)
  rcases mul_eq_zero.1 (show (SmoothDisc.val p.1 1 - 1) * (SmoothDisc.val p.1 1 + 1) = 0 by
    nlinarith) with e | e
  · exact .inl (plane_ext h0 (sub_eq_zero.1 e))
  · exact .inr (plane_ext h0 (eq_neg_of_add_eq_zero_left e))

lemma continuous_val_zero : Continuous fun p : bigon.punctured => SmoothDisc.val p.1 0 :=
  ((PiLp.continuous_apply 2 _ 0).comp continuous_val).comp continuous_subtype_val

end Bigon

namespace BigonSkeinAlgebra

open CoordinateSL2 (gen eq_of_rel)

instance (q : (ZMod 2)ˣ) : CommRing (CoordinateSL2 q) :=
  { (inferInstance : Ring (CoordinateSL2 q)) with
    mul_comm := CoordinateSL2.mul_comm_of_eq_one (Subsingleton.elim q 1) }

/-- The sign exchange on the left edge, the transposed generic matrix on the right edge. -/
def entryMatrix : EdgeMatrix bigon.punctured (CoordinateSL2 ((1 : (ZMod 2)ˣ) ^ 4)) :=
  EdgeMatrix.ofSide (f := fun p => SmoothDisc.val p.1 0) Bigon.continuous_val_zero
    (fun _ => Bigon.val_zero_ne_zero) (fun s t => if s = t then 0 else 1)
    (fun s t => standardEntry _ t s) (by simp) (by
      have h2 := StatedCharacter.add_self_eq_zero
        (gen (q := (1 : (ZMod 2)ˣ) ^ 4) .b * gen .c)
      have ad := eq_of_rel (q := (1 : (ZMod 2)ˣ) ^ 4) .a_d
      have hinv : ((((1 : (ZMod 2)ˣ) ^ 4)⁻¹ : (ZMod 2)ˣ) : ZMod 2) = 1 := by simp
      rw [hinv, one_smul] at ad
      simp only [standardEntry, reduceIte, show (-1 : ℤˣ) ≠ 1 by decide]
      rw [ad, mul_comm (gen .c), add_assoc, h2, add_zero])

/-- The values of the entries on the arcs, extended to the bigon algebra. -/
def entryHom :
    BigonSkeinAlgebra (1 : (ZMod 2)ˣ) →ₐ[ZMod 2] CoordinateSL2 ((1 : (ZMod 2)ˣ) ^ 4) :=
  StatedSkeinAlgebra.edgeCharacter entryMatrix bigon.puncturedOrientation

/-- Parallel arcs go to the product of their entries. -/
theorem entryHom_parallelArcs {n : ℕ} (η μ : Fin n → ℤˣ) :
    entryHom (parallelArcs (1 : (ZMod 2)ˣ) η μ) = ∏ i, standardEntry _ (η i) (μ i) := by
  refine (StatedSkeinAlgebra.edgeCharacter_mk _ _ _).trans ((if_pos rfl).trans ?_)
  refine Finset.prod_congr rfl fun i _ => ?_
  have hy := Bigon.sq_arcPos_lt n i
  have hl : SmoothDisc.val ((Bigon.parallelTangle η μ).endPoint (i, false)).proj.1.1 0 < 0 := by
    show SmoothDisc.val (Bigon.chordPoint _ (endTime false)) 0 < 0
    rw [Bigon.val_chordPoint hy (Bigon.endTime_mem _)]
    simp [Bigon.chordCoord, endTime, Bigon.halfWidth_pos hy]
  have hr : ¬SmoothDisc.val ((Bigon.parallelTangle η μ).endPoint (i, true)).proj.1.1 0 < 0 := by
    show ¬SmoothDisc.val (Bigon.chordPoint _ (endTime true)) 0 < 0
    rw [Bigon.val_chordPoint hy (Bigon.endTime_mem _)]
    norm_num [Bigon.chordCoord, endTime, (Bigon.halfWidth_pos hy).le]
  have e₀ : (Bigon.parallelTangle η μ).state (i, false) = η i := rfl
  have e₁ : (Bigon.parallelTangle η μ).state (i, true) = μ i := rfl
  simp only [rowPairing, StatedTangle.endRow, entryMatrix, EdgeMatrix.ofSide, if_pos hl, if_neg hr,
    e₀, e₁]
  rcases Int.units_eq_one_or (η i) with e | e <;> simp [e]

theorem entryHom_arc (ν μ : ℤˣ) :
    entryHom (arc (1 : (ZMod 2)ˣ) ν μ) = standardEntry _ ν μ :=
  (entryHom_parallelArcs (fun _ : Fin 1 => ν) fun _ => μ).trans (Fintype.prod_unique _)

theorem image_canonicalBasis_entryHom :
    entryHom '' canonicalBasis (1 : (ZMod 2)ˣ) =
      CoordinateSL2.canonicalBasis ((1 : (ZMod 2)ˣ) ^ 4) :=
  image_canonicalBasis_of_standard entryHom_arc

/-- Over two elements at `u = 1` the members of `B_can` are linearly independent. -/
theorem linearIndepOn_canonicalBasis :
    LinearIndepOn (ZMod 2) id (canonicalBasis (1 : (ZMod 2)ˣ)) := by
  have key : ∀ q : (ZMod 2)ˣ,
      LinearIndependent (ZMod 2) (CoordinateSL2.basisMonomial (q := q)) := fun q => by
    obtain rfl : q = 1 := Subsingleton.elim _ _
    exact CoordinateSL2.linearIndependent_basisMonomial
  have hlin := key ((1 : (ZMod 2)ˣ) ^ 4)
  refine LinearIndependent.of_comp entryHom.toLinearMap ?_
  choose i hi using fun x : canonicalBasis (1 : (ZMod 2)ˣ) =>
    (show entryHom x.1 ∈
        range (CoordinateSL2.basisMonomial (q := (1 : (ZMod 2)ˣ) ^ 4)) from
      (CoordinateSL2.range_basisMonomial (q := (1 : (ZMod 2)ˣ) ^ 4)).symm.subset
        (image_canonicalBasis_entryHom.subset (mem_image_of_mem _ x.2)))
  have hinj : Function.Injective i := fun x y h => Subtype.ext <| by
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    have e : entryHom x = entryHom y := by rw [← hi ⟨x, hx⟩, ← hi ⟨y, hy⟩, h]
    rw [canonicalBasis_eq_arcWord] at hx hy
    obtain ⟨L, hL, rfl⟩ := hx
    obtain ⟨L', hL', rfl⟩ := hy
    obtain ⟨l, m, n, s, rfl⟩ := sorted_blocks hL
    obtain ⟨l', m', n', s', rfl⟩ := sorted_blocks hL'
    rw [map_arcWord_blocks entryHom_arc, map_arcWord_blocks entryHom_arc] at e
    have hb : ∀ (l m n : ℕ) (s : ℤˣ), gen .c ^ l * (if s = 1 then gen .a else gen .d) ^ m *
        gen .b ^ n =
        CoordinateSL2.basisMonomial (q := (1 : (ZMod 2)ˣ) ^ 4)
          (if s = 1 then ((m : ℤ), l, n) else (-(m : ℤ), l, n)) := by
      intro l m n s
      rcases Int.units_eq_one_or s with rfl | rfl
      · simp [CoordinateSL2.basisMonomial]
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [CoordinateSL2.basisMonomial]
        · rw [if_neg (by decide), if_neg (by decide), CoordinateSL2.basisMonomial,
            if_neg (by simp only; omega)]
          simp
    rw [hb, hb] at e
    have := hlin.injective e
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or s' with rfl | rfl <;>
      simp at this <;> obtain ⟨h₁, rfl, rfl⟩ := this <;>
      first
        | (obtain rfl : m = m' := by omega); rfl
        | (obtain rfl : m = 0 := by omega); (obtain rfl : m' = 0 := by omega); rfl
  exact (show (entryHom.toLinearMap ∘ fun x : canonicalBasis (1 : (ZMod 2)ˣ) => id (x : _)) =
      CoordinateSL2.basisMonomial ∘ i from funext fun x => (hi x).symm) ▸ hlin.comp i hinj

end BigonSkeinAlgebra

end Canon.Skein

end
