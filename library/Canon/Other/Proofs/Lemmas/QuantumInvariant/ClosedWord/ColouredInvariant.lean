import Canon.Other.Proofs.Knot.Tangle.BraidTangle
import Canon.Other.Proofs.Lemmas.QuantumGroup.HopfLinkTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.PiRMatrix
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixWordIndependence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredModule
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LineTensorPower
import Canon.Other.Proofs.QuantumInvariant.ColouredModuleInvariant
import Canon.Other.Proofs.QuantumInvariant.Evaluation

/-!
# Closed words in modules of a quantum group and their coloured invariants

In a ribbon category of modules of a quantum group whose braiding and twist are those of the
R-matrix, the trace of the action of a word on a line of coloured modules is the number of the
closed braid of that word, read upwards, with those colours.

## Main results

* `Canon.LusztigSpecialisation.catTrace_act_eq_of_isColouredInvariant`
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

namespace Canon.LusztigSpecialisation

open SlicedTangle BraidWord BraidLine CableFormula
open BraidGroup (left right)

universe u w

section Pairs

variable {R : Type*} [CommRing R] {J : Type*} [Fintype J] [DecidableEq J] {V : J → Type*}
  [∀ j, AddCommGroup (V j)] [∀ j, Module R (V j)]

/-- Maps exchanging each pair of summands, assembled on the square of the sum. -/
def pairSum (φ : ∀ a b, V a ⊗[R] V b →ₗ[R] V b ⊗[R] V a) :
    Module.End R ((∀ j, V j) ⊗[R] ∀ j, V j) :=
  ∑ a, ∑ b, TensorProduct.map (LinearMap.single R V b) (LinearMap.single R V a) ∘ₗ φ a b ∘ₗ
    TensorProduct.map (LinearMap.proj a) (LinearMap.proj b)

theorem pairSum_comp_map_single (φ : ∀ a b, V a ⊗[R] V b →ₗ[R] V b ⊗[R] V a) (a b : J) :
    pairSum φ ∘ₗ TensorProduct.map (LinearMap.single R V a) (LinearMap.single R V b) =
      TensorProduct.map (LinearMap.single R V b) (LinearMap.single R V a) ∘ₗ φ a b := by
  refine TensorProduct.ext' fun u v => ?_
  simp only [pairSum, LinearMap.comp_apply, LinearMap.sum_apply, TensorProduct.map_tmul,
    LinearMap.proj_apply, LinearMap.coe_single]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro b' _ hb
    rw [Pi.single_eq_of_ne hb]
    simp
  · simp
  · intro a' _ ha
    refine Finset.sum_eq_zero fun b' _ => ?_
    rw [Pi.single_eq_of_ne ha]
    simp
  · simp

theorem pairSum_mul (φ ψ : ∀ a b, V a ⊗[R] V b →ₗ[R] V b ⊗[R] V a)
    (h : ∀ a b, φ b a ∘ₗ ψ a b = LinearMap.id) : pairSum φ * pairSum ψ = 1 := by
  refine TensorProduct.ext' fun x y => ?_
  rw [← Finset.univ_sum_single x, ← Finset.univ_sum_single y]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  have h₁ := LinearMap.congr_fun (pairSum_comp_map_single ψ a b) (x a ⊗ₜ[R] y b)
  have h₂ := LinearMap.congr_fun (pairSum_comp_map_single φ b a) (ψ a b (x a ⊗ₜ[R] y b))
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.coe_single] at h₁ h₂
  rw [Module.End.mul_apply, h₁, h₂, ← LinearMap.comp_apply (φ b a) (ψ a b), h a b,
    Module.End.one_apply, LinearMap.id_apply, TensorProduct.map_tmul]
  rfl

theorem comm_comp_sum_eq_pairSum (S : ∀ a b, V a ⊗[R] V b →ₗ[R] V a ⊗[R] V b) :
    (TensorProduct.comm R (∀ l, V l) (∀ l, V l)).toLinearMap ∘ₗ
        (∑ a, ∑ b, TensorProduct.map (LinearMap.single R V a) (LinearMap.single R V b) ∘ₗ S a b ∘ₗ
          TensorProduct.map (LinearMap.proj a) (LinearMap.proj b)) =
      pairSum fun a b => (TensorProduct.comm R (V a) (V b)).toLinearMap ∘ₗ S a b := by
  refine TensorProduct.ext' fun x y => ?_
  simp only [pairSum, LinearMap.comp_apply, LinearMap.sum_apply, LinearEquiv.coe_coe, map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact (TensorProduct.map_comm _ _ _).symm

end Pairs

variable {I : Type u} [Fintype I] {D : CartanDatum I} {k : Type w} [Field k] [CharZero k]
  {ζ s : kˣ} {word : List I}
  (P : ObjectProperty (FinDimModule k (LusztigSpecialisation D ζ))) [P.IsMonoidal]
  [IsClosedUnderRightDuals P] [BraidedCategory P.FullSubcategory]

attribute [local instance] DualClosed.rightRigidCategory

variable [RibbonCategory P.FullSubcategory] {J : Type} [Fintype J] [DecidableEq J]
  (F : J → P.FullSubcategory)

/-- The module of an end inside the sum of the modules of the colours: its own summand if it
points up. -/
def endInclusion : ∀ a : TangleEnd J, (endObject F a).obj →ₗ[k] (∀ j, (F j).obj)
  | (j, true) => LinearMap.single k (fun l => (F l).obj) j
  | (_, false) => 0

/-- The sum of the modules of the colours projected to the module of an end. -/
def endProjection : ∀ a : TangleEnd J, (∀ j, (F j).obj) →ₗ[k] (endObject F a).obj
  | (j, true) => LinearMap.proj j
  | (_, false) => 0

/-- The crossing of each pair of colours, assembled on the square of the sum of their modules. -/
def crossingSum (o : Bool) : Module.End k ((∀ j, (F j).obj) ⊗[k] ∀ j, (F j).obj) :=
  pairSum (V := fun l => (F l).obj) fun a b => moduleMap (overUnder (F a) (F b) o)

omit [Fintype I] [IsClosedUnderRightDuals P] [RibbonCategory P.FullSubcategory] in
/-- On the summand of two colours the assembled crossing is their crossing. -/
theorem crossingSum_comp_map_single (o : Bool) (a b : J) :
    crossingSum P F o ∘ₗ TensorProduct.map (LinearMap.single k (fun l => (F l).obj) a)
        (LinearMap.single k (fun l => (F l).obj) b) =
      TensorProduct.map (LinearMap.single k (fun l => (F l).obj) b)
        (LinearMap.single k (fun l => (F l).obj) a) ∘ₗ moduleMap (overUnder (F a) (F b) o) :=
  pairSum_comp_map_single (V := fun l => (F l).obj) _ a b

omit [Fintype I] [IsClosedUnderRightDuals P] [RibbonCategory P.FullSubcategory] in
/-- Crossing over undoes crossing under. -/
theorem crossingSum_mul : crossingSum P F true * crossingSum P F false = 1 :=
  pairSum_mul (V := fun l => (F l).obj) _ _ fun a b =>
    congrArg moduleMap (BraidedCategory.braiding (F b) (F a)).inv_hom_id

/-- The trace of the action of a word on a line of coloured modules is the number of the closed
braid of the word read upwards, with those colours. -/
theorem catTrace_act_eq_of_isColouredInvariant (hD : D.IsFiniteType)
    (hβ : ∀ A B : P.FullSubcategory,
      IsRMatrixCommutor D ζ s word A.obj B.obj (β_ A B).hom.hom.hom.hom.hom)
    (hθ : ∀ A : P.FullSubcategory,
      IsInverseRibbonAction D ζ s word A.obj (RibbonCategory.twist A).hom.hom.hom.hom.hom)
    {n : ℕ} (c : Fin n → J) (v : BraidWord n)
    (hv : top (upEnds c) (natLetters v) = upEnds c) {x : k}
    (hx : IsColouredInvariant D ζ s (fun j => (F j).obj) (BraidGroup.ofWord (v.reverse : BraidWord n))
      c x) :
    (catTrace (act (endObject F) (upEnds c) (natLetters v) ≫
      eqToHom (congrArg (endsObject F) hv))).hom.hom.hom.hom (1 : k) = x := by
  obtain ⟨-, hfd, -, -, _, R, ρ, hR, hρ, rfl⟩ := hx.exists_eq_trace
  choose R₀ hR₀ hc using fun a b => hβ (F a) (F b)
  obtain ⟨hs, hword, -⟩ := (hβ (𝟙_ _) (𝟙_ _)).choose_spec.1
  obtain rfl := hR.eq_of_isFiniteType hD
    (isRMatrixAction_piRMatrix hs hword hR₀)
  have hT : (TensorProduct.comm k (∀ l, (F l).obj) (∀ l, (F l).obj)).toLinearMap ∘ₗ piRMatrix R₀ =
      crossingSum P F true := by
    refine (comm_comp_sum_eq_pairSum (V := fun l => (F l).obj) R₀).trans ?_
    exact congrArg pairSum (funext fun a => funext fun b => (hc a b).symm)
  have hletter : ∀ (i : Fin (n - 1)) (o : Bool),
      ((ρ (cond o (BraidGroup.σ i) (BraidGroup.σ i)⁻¹) :
          (Module.End k (⨂[k] _ : Fin n, ∀ l, (F l).obj))ˣ) :
        Module.End k (⨂[k] _ : Fin n, ∀ l, (F l).obj)) = letterEnd (crossingSum P F) (i, o) := by
    intro i o
    have hσ : ((ρ (BraidGroup.σ i) : (Module.End k (⨂[k] _ : Fin n, ∀ l, (F l).obj))ˣ) :
        Module.End k (⨂[k] _ : Fin n, ∀ l, (F l).obj)) =
          letterEnd (crossingSum P F) (i, true) := by
      rw [hρ, hT]
      rfl
    cases o
    · rw [cond_false, map_inv]
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [hσ, letterEnd, letterEnd, ← pairMap_mul, crossingSum_mul, pairMap_one]
    · exact hσ
  have hword' : ∀ u : BraidWord n,
      ((ρ (BraidGroup.ofWord u) : (Module.End k (⨂[k] _ : Fin n, ∀ l, (F l).obj))ˣ) :
        Module.End k (⨂[k] _ : Fin n, ∀ l, (F l).obj)) =
          (u.map (letterEnd (crossingSum P F))).prod := by
    intro u
    induction u with
    | nil =>
      rw [BraidGroup.ofWord_nil, map_one]
      rfl
    | cons a u ih =>
      obtain ⟨i, o⟩ := a
      rw [BraidGroup.ofWord_cons, map_mul, Units.val_mul, hletter, ih, List.map_cons,
        List.prod_cons]
  have hmem : ∀ a ∈ upEnds c, ∃ j, a = (j, true) := fun a ha => by
    rw [upEnds_eq_ofFn, List.mem_ofFn] at ha
    obtain ⟨p, rfl⟩ := ha
    exact ⟨_, rfl⟩
  have hget : ∀ (p : Fin n) a, (upEnds c)[(p : ℕ)]? = some a → a = (c p, true) := fun p a ha => by
    rw [upEnds_eq_ofFn, List.getElem?_ofFn, dif_pos p.isLt, Option.some.injEq] at ha
    exact ha.symm
  rw [hword', trace_prod_mul_map_eq (endObject F) (endInclusion P F) (endProjection P F)
    (isPivotalElement_pivotalElement hD).isGroupLikeElem (crossingSum P F) (upEnds c)
    (fun a ha => by
      obtain ⟨j, rfl⟩ := hmem a ha
      exact LinearMap.ext fun u => Pi.single_eq_same (M := fun l => (F l).obj) j u)
    (fun o a ha b hb => by
      obtain ⟨i, rfl⟩ := hmem a ha
      obtain ⟨j, rfl⟩ := hmem b hb
      exact crossingSum_comp_map_single P F o i j)
    (by rw [upEnds_eq_ofFn, List.length_ofFn])
    (fun p => colouredPivot D ζ (fun j => (F j).obj) (c p))
    (fun p a ha => by
      obtain rfl := hget p a ha
      rw [colouredPivot]
      refine LinearMap.ext fun y => ?_
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, DistribSMul.toLinearMap_apply,
        FinDimModule.smul_def]
      show _ = LinearMap.single k (fun l => (F l).obj) (c p)
        ((F (c p)).obj.action (pivotalElement D ζ) (y (c p)))
      congr!)
    v hv]
  exact catTrace_apply_one_eq_trace P hD (hβ _ _) (hθ _) _

end Canon.LusztigSpecialisation

end
