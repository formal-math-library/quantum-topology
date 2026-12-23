/-
Tests for the restriction of a weight representation along a morphism of root data.
-/
import Canon.Published3.QuantumGroup.WeightRepRestrict
import Canon.Published3.QuantumGroup.WeightRepTensor
import Canon.Lemmas.Links3.QuantumGroup.WeightRepExample

/-!
# Tests for the restriction of a weight representation

The elements `K_μ` of the restriction are those of the pulled back coweights, the restriction along
the identity changes nothing, and the values on the simple coroots become weights for the simply
connected cover of the derived group.  The determinant of `GL₂` restricts to the trivial
representation of `SL₂`.
-/

noncomputable section

universe u

open TensorProduct

namespace Published3.QuantumGroup.WeightRep.RestrictTest

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ}
  {X' : Type*} [AddCommGroup X'] {α' : I → X'} {h' : I → X' →+ ℤ}
  {D' : ∀ i j, h' i (α' j) = C.cartan i j}
  (φ : X →+ X') (hα : ∀ i, φ (α i) = α' i) (hh : ∀ i x, h' i (φ x) = h i x)
  (M N : WeightRep D k q)

/-- A vector of weight `x` gets the weight `φ x`. -/
theorem mem_weight {x : X} {v : M.V} (hv : v ∈ M.weight x) :
    v ∈ (restrict (D' := D') φ hα hh M).weight (φ x) :=
  le_biSup M.weight (s := φ ⁻¹' {φ x}) rfl hv

/-- **The torus.**  The element `K_μ` acts on the restriction as the element of the coweight
`x ↦ ⟨μ, φ x⟩` acts on `M`. -/
theorem restrict_K (μ : X' →+ ℤ) :
    (restrict (D' := D') φ hα hh M).K μ = M.K (μ.comp φ) :=
  M.linearMap_ext fun _ _ hv => ((restrict (D' := D') φ hα hh M).K_apply μ
    (mem_weight φ hα hh M hv)).trans (M.K_apply (μ.comp φ) hv).symm

/-- If `φ` is injective, the weight space of `φ x` is that of `x`. -/
theorem weight_of_injective (hφ : Function.Injective φ) (x : X) :
    (restrict (D' := D') φ hα hh M).weight (φ x) = M.weight x :=
  le_antisymm (iSup₂_le fun _ hy => (congrArg M.weight (hφ hy)).le) fun _ hv =>
    mem_weight φ hα hh M hv

/-- The weights of the restriction are values of `φ`. -/
theorem weight_of_notMem {y : X'} (hy : y ∉ Set.range φ) :
    (restrict (D' := D') φ hα hh M).weight y = ⊥ :=
  eq_bot_iff.2 (iSup₂_le fun x hx => (hy ⟨x, hx⟩).elim)

/-- A morphism of weight representations is a morphism of their restrictions. -/
theorem mem_homSubmodule {f : M.V →ₗ[k] N.V} (hf : f ∈ homSubmodule M N) :
    f ∈ homSubmodule (restrict (D' := D') φ hα hh M) (restrict (D' := D') φ hα hh N) := by
  refine ⟨hf.1, hf.2.1, fun y => ?_⟩
  have h1 : ⨆ x ∈ φ ⁻¹' {y}, M.weight x ≤ (⨆ x ∈ φ ⁻¹' {y}, N.weight x).comap f :=
    iSup₂_le fun x hx v hv => le_biSup N.weight hx (hf.2.2 x v hv)
  exact fun v hv => h1 hv

/-- The restriction along the identity is the representation itself. -/
theorem id_mem_homSubmodule :
    LinearMap.id ∈ homSubmodule M (restrict (D' := D) (AddMonoidHom.id X) (fun _ => rfl)
      (fun _ _ => rfl) M) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ hv => mem_weight _ _ _ M hv⟩

/-- **The simply connected cover.**  Restriction along the map that sends a weight `x` to its values
on the simple coroots: a vector of weight `x` gets the weight `i ↦ ⟨h i, x⟩`. -/
theorem mem_weight_coroot {x : X} {v : M.V} (hv : v ∈ M.weight x) :
    v ∈ (restrict (α' := fun j i => C.cartan i j) (h' := Pi.evalAddMonoidHom fun _ => ℤ)
      (D' := fun _ _ => rfl) (AddMonoidHom.pi h) (fun j => funext fun i => D i j) (fun _ _ => rfl)
      M).weight fun i => h i x :=
  mem_weight _ _ _ M hv

section GeneralLinear

/-- The root datum of `GL₂`: the weights are pairs of integers, the simple root is `(1, -1)` and the
simple coroot is the difference of the two entries. -/
theorem glTwo_pairing : ∀ i j : Unit,
    (fun _ : Unit => AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ) i
      ((fun _ : Unit => ((1, -1) : ℤ × ℤ)) j) = (CartanDatum.rankOne 1 Nat.one_pos).cartan i j :=
  fun _ _ => rfl

variable (k q)

/-- The determinant of `GL₂`, a representation of rank one and weight `(1, 1)`. -/
def determinant : WeightRep glTwo_pairing k q where
  V := k
  weight := singleDegree k k (1, 1)
  iSupIndep_weight := iSupIndep_singleDegree k k _
  iSup_weight := iSup_singleDegree k k _
  E _ := 0
  F _ := 0
  E_mem _ _ _ _ := zero_mem _
  F_mem _ _ _ _ := zero_mem _
  lie_self i x v hv := by
    by_cases hx : x = (1, 1)
    · rw [hx]
      change (0 : k) - 0 = qInt _ 0 • v
      rw [qInt_zero, zero_smul, sub_self]
    · rw [eq_zero_of_mem_singleDegree k k hx hv, smul_zero]
      exact sub_self 0
  lie_of_ne _ _ _ := rfl
  serre_E i j hij := (hij (Subsingleton.elim i j)).elim
  serre_F i j hij := (hij (Subsingleton.elim i j)).elim

/-- **The determinant** restricts to the trivial representation of `SL₂`. -/
theorem restrict_determinant :
    LinearMap.id ∈ homSubmodule (trivial slTwo_pairing k q) (restrict (D' := slTwo_pairing)
      (AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ) (fun _ => rfl) (fun _ _ => rfl)
      (determinant k q)) := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun x v hv => ?_⟩
  by_cases hx : x = 0
  · rw [hx]
    exact mem_weight (D' := slTwo_pairing) (AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ)
      (fun _ => rfl) (fun _ _ => rfl) (determinant k q) (x := (1, 1))
      ((singleDegree_self k k ((1, 1) : ℤ × ℤ)).ge Submodule.mem_top)
  · obtain rfl : v = (0 : k) := eq_zero_of_mem_singleDegree k k hx hv
    exact Submodule.zero_mem _

end GeneralLinear

end Published3.QuantumGroup.WeightRep.RestrictTest

end
