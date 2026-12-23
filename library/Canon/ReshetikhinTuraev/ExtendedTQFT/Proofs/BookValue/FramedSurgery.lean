/-
The value of surgery on a closed braid with arbitrary framings.
-/
import Canon.Lemmas.Braid.ClosureInertia
import Canon.Lemmas.ReshetikhinTuraev.FramedClosure
import Canon.Lemmas.ReshetikhinTuraev.SphereValue

/-!
# Surgery on a closed braid with arbitrary framings

The closure of a braid word with any integers as framings is the closure of another word with its
blackboard framing.  The value of the surgery is a sum over the colourings of the first word, with
the twists of the colours to the powers by which the framings of the components differ.

## Main definitions

* `ReshetikhinTuraev.framedMatrix w fr`: the linking matrix of the closure with the framings `fr`.
* `ReshetikhinTuraev.framedSum k θ V w fr`: the sum over the colourings of the framed closure.

## Main results

* `ReshetikhinTuraev.isInvariant_of_isClosedBraidFrom`: the invariant of the surgery.
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory Limits TensorCat
open scoped Manifold ContDiff

namespace ReshetikhinTuraev

open Braid braidClosureValue

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {J : Type*} (V : J → C) [HasBiproduct V]

/-- The linking matrix of the closure of a word with the integers `fr` as framings. -/
def framedMatrix {n : ℕ} (w : List (Fin (n - 1) × Bool)) (fr : Component w → ℤ) :
    Matrix (Component w) (Component w) ℤ :=
  fun c d => if c = d then fr c else linkingMatrix w c d

variable (k θ)

/-- The sum over the colourings of the closure of a word with the integers `fr` as framings. -/
def framedSum [Fintype J] {n : ℕ} (w : List (Fin (n - 1) × Bool)) (fr : Component w → ℤ) : k :=
  ∑ col : Component w → J,
    (∏ c, ribbonScalarDim k θ (V (col c)) *
      twistScalar k θ (V (col c)) ^ (fr c - linkingMatrix w c c)) *
      endScalar k (colouredTrace θ V w col)

variable {k θ}

section Closure

variable {n n' m : ℕ} {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
  {L L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {e : Fin m → Component w} {e' : Fin m → Component w'} {fr : Component w → ℤ}

/-- The value of a word that closes to the same link with other framings. -/
theorem kirbySum_of_isFramedClosure (hθ : IsRibbon θ)
    (h1 : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hV : ∀ j, Function.Bijective (algebraMap k (End (V j)))) [Fintype J]
    (h : IsFramedClosure w L e) (h' : IsFramedClosure w' L' e') (hL : L.toLink.IsotopicB L'.toLink)
    (hfr : ∀ c, L'.framing c = fr (e c)) :
    kirbySum k θ V w' = framedSum k θ V w fr := by
  have hL0 : ∀ c, L.framing c = linkingMatrix w (h.equiv c) (h.equiv c) := fun c => by
    obtain ⟨f, L₀, -, -, -, hfr⟩ := id h
    exact hfr c
  rw [kirbySum, framedSum, ← (Equiv.arrowCongr h'.equiv (Equiv.refl J)).sum_comp,
    ← (Equiv.arrowCongr h.equiv (Equiv.refl J)).sum_comp]
  refine Finset.sum_congr rfl fun col _ => ?_
  have hc : ∀ {N : ℕ} {v : List (Fin (N - 1) × Bool)} (g : Fin m ≃ Component v),
      Equiv.arrowCongr g (Equiv.refl J) col = col ∘ g.symm := fun g => rfl
  rw [hc, hc, colouredTrace_of_isFramedClosure V hθ hV h h' hL col, endScalar_smul h1, ← mul_assoc,
    ← h'.equiv.prod_comp, ← h.equiv.prod_comp]
  refine congrArg (· * _) ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rw [hL0, hfr]
  rfl

/-- The signature of a word that closes to the same link with other framings. -/
theorem signature_of_isFramedClosure (h : IsFramedClosure w L e) (h' : IsFramedClosure w' L' e')
    (hL : L.toLink = L'.toLink) (hfr : ∀ c, L'.framing c = fr (e c)) :
    braidClosureValue.signature w' = ((framedMatrix w fr).map (Int.cast : ℤ → ℝ)).signature := by
  have key : Matrix.reindex h'.equiv.symm h'.equiv.symm
        ((linkingMatrix w').map (Int.cast : ℤ → ℝ)) =
      Matrix.reindex h.equiv.symm h.equiv.symm ((framedMatrix w fr).map (Int.cast : ℤ → ℝ)) := by
    ext a b
    refine congrArg (Int.cast : ℤ → ℝ) ?_
    change linkingMatrix w' (e' a) (e' b) =
      if e a = e b then fr (e a) else linkingMatrix w (e a) (e b)
    rw [← h'.linkingMatrix_apply, ← h.linkingMatrix_apply, ← hL]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, ← hfr]
      exact if_pos rfl
    · rw [if_neg fun he => hab (h.bijective.1 he)]
      exact (if_neg hab).trans (if_neg hab).symm
  rw [braidClosureValue.signature, ← Matrix.signature_reindex h'.equiv.symm, key,
    Matrix.signature_reindex]

end Closure

/-- **The invariant of surgery on a closed braid with any framings**: the value of the word with
the framings on the diagonal of its linking matrix and the twists of the colours to the powers by
which the framings differ from those of the diagram. -/
theorem isInvariant_of_isClosedBraidFrom {k : Type w} [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : k} (hC : IsModular k θ)
    (hD : D ^ 2 = premodularDim k θ) [Fintype (SimpleClass C)]
    [HasBiproduct fun a : SimpleClass C => a.out] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [ConnectedSpace M]
    {o : Manifold.Orientation I M} {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {f : Fin m → Fin n} {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hw : IsClosedBraidFrom w f L₀) (hL : L.toLink.IsotopicB L₀.toSphere) {fr : Component w → ℤ}
    (hfr : ∀ c, L.framing c = fr (Component.mk w (f c))) (hs : Kirby.IsSurgery L M o) :
    IsInvariant k θ D M o
      (gaussSumInv k θ (fun a : SimpleClass C => a.out) ^
          ((framedMatrix w fr).map (Int.cast : ℤ → ℝ)).signature *
        D ^ (-((framedMatrix w fr).map (Int.cast : ℤ → ℝ)).signature -
          (Fintype.card (Component w) : ℤ) - 1) *
        framedSum k θ (fun a : SimpleClass C => a.out) w fr) := by
  have hF := hC.1.1
  have := hF.monoidalPreadditiveB
  have := hF.monoidalLinear
  have hS : ∀ (X : C) [Simple X], Function.Bijective (algebraMap k (End X)) := fun X _ =>
    IsLocallyFinite.bijective_algebraMap_end k X
  have h : IsFramedClosure w
      (⟨L.toLink, fun c => linkingMatrix w (Component.mk w (f c)) (Component.mk w (f c))⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (fun c => Component.mk w (f c)) := ⟨f, L₀, hw, hL, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨n', w', e', h'⟩ := h.exists_framing L.framing
  have hcard : Fintype.card (Component w') = Fintype.card (Component w) :=
    Fintype.card_congr (h'.equiv.symm.trans h.equiv)
  refine IsInvariant.of_isSurgeryValue hC (fun X _ => hS X) hD
    ⟨n', w', ⟨m, L, e', h', hs⟩, inferInstance, inferInstance, ?_⟩
  rw [braidClosureValue, ofFamily, signature_of_isFramedClosure h h' rfl hfr, hcard,
    kirbySum_of_isFramedClosure _ hC.1.2 hF.unit_end (fun a => hS a.out) h h'
      (Knot.Link.IsotopicB.refl _) hfr]

/-- The components of the closure of a pure word have no crossings with themselves. -/
theorem linkingMatrix_self_of_pure {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (hw : strandPerm w = 1) (c : Component w) : linkingMatrix w c c = 0 := by
  have h := two_mul_linkingMatrix w c c
  rw [Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_] at h
  · omega
  · refine ite_eq_right_iff.2 fun hab => ?_
    have hs := (Component.mk_eq_mk_iff w a b).1 (hab.1.trans hab.2.symm)
    rw [hw, Equiv.Perm.sameCycle_one] at hs
    rw [hs, crossing_self]

end ReshetikhinTuraev

end
