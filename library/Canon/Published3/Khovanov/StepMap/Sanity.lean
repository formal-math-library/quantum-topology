/-
Tests for the chain map of a step of a movie.
-/
import Canon.Khovanov.BirthDeath.Sanity
import Canon.Khovanov.Saddle.Sanity
import Canon.KhovanovRozansky.CobordismMap
import Canon.Lemmas.Khovanov.BatsonSeedComplex
import Canon.Published3.Khovanov.MoveMap.Sanity
import Canon.Published3.Khovanov.StepMap

/-!
# Tests for `Published3.Khovanov.IsStepMap`

* The map of every step commutes with the differentials, keeps the homological degree and shifts the
  quantum degree by the degree of the step.
* The map of an isotopy is bijective, that of a birth injective and that of a death surjective.
* The birth of a circle on the empty diagram has the map `1 ↦ 1` and its death the map `1 ↦ 0`,
  `x ↦ 1`.
* The saddle that joins two round circles has the map `m`, the one that splits a round circle has
  the map `Δ`.
-/

namespace Published3.Khovanov.StepMapSanity

open Diagram Diagram.Example KhovanovB Knot CubeRelabel IsotopyMapSanity MoveMapSanity

universe u

variable {R : Type u} [CommRing R] {X Y : Σ D : PD, D.Orientation}

/-- Law. The map of a step commutes with the differentials. -/
theorem differential_comp {k : MoveKind} {f : (EnhancedState X.1 → R) →ₗ[R] (EnhancedState Y.1 → R)}
    (h : IsStepMap R k X Y f) : differential R Y.1 ∘ₗ f = f ∘ₗ differential R X.1 := by
  induction h with
  | isotopy φ => exact LinearMap.ext (differential_isotopyMap φ)
  | move h => exact h.1.1
  | inverseMove h => exact h.1.1
  | birth D => exact BirthDeathSanity.differential_comp_birthMap R D
  | death D => exact BirthDeathSanity.differential_comp_deathMap R D
  | saddle D c => exact SaddleSanity.differential_comp_saddleMap D c
  | conj φ ψ _ _ _ ih =>
    refine LinearMap.ext fun z => ?_
    have := LinearMap.congr_fun ih (isotopyMap R φ z)
    simp only [LinearMap.comp_apply] at this ⊢
    rw [differential_isotopyMap, this, differential_isotopyMap]

/-- If two oriented diagrams have as many positive and as many negative crossings, then a map that
shifts the degree of Khovanov's bracket by `e` shifts the quantum degree by `e`. -/
theorem map_le_of_card {f : (EnhancedState X.1 → R) →ₗ[R] (EnhancedState Y.1 → R)} {e : ℤ}
    (hs : ∀ ε, (Finset.univ.filter fun c => Y.1.sign Y.2 c = ε).card =
      (Finset.univ.filter fun c => X.1.sign X.2 c = ε).card)
    (hf : ∀ i j z, z ∈ bracketPiece R X.1 i j → f z ∈ bracketPiece R Y.1 i (j + e)) (i j : ℤ) :
    (bigradedCochains R X.1 X.2 i j).map f ≤ bigradedCochains R Y.1 Y.2 i (j + e) := by
  rintro _ ⟨z, hz, rfl⟩
  rw [SetLike.mem_coe, bigradedCochains_eq_shiftedBracketPiece] at hz
  rw [bigradedCochains_eq_shiftedBracketPiece, hs, hs]
  convert hf _ _ z hz using 2
  ring

/-- Law. The map of a step keeps the homological degree and shifts the quantum degree by the degree
of the step. -/
theorem map_bigradedCochains_le {k : MoveKind}
    {f : (EnhancedState X.1 → R) →ₗ[R] (EnhancedState Y.1 → R)} (h : IsStepMap R k X Y f)
    (i j : ℤ) : (bigradedCochains R X.1 X.2 i j).map f ≤
      bigradedCochains R Y.1 Y.2 i (j + KhovanovRozansky.stepEulerCharacteristic k) := by
  have zero : ∀ X : Σ D : PD, D.Orientation,
      bigradedCochains R X.1 X.2 i j = bigradedCochains R X.1 X.2 i (j + 0) := by simp
  induction h with
  | isotopy φ hφ => exact ((isGradedChainMap_isotopyMap φ hφ).2 i j).trans_eq (zero _)
  | move h => exact (h.1.2 i j).trans_eq (zero _)
  | inverseMove h => exact (h.1.2 i j).trans_eq (zero _)
  | birth D o o' ho =>
    refine map_le_of_card (fun ε => ?_) (fun i j z hz => ?_) i j
    · simp only [PD.sign, ho]
      rfl
    · exact BirthDeathSanity.birthMap_mem_bracketPiece D hz
  | death D o o' ho =>
    refine map_le_of_card (fun ε => ?_) (fun i j z hz => ?_) i j
    · simp only [PD.sign, ho]
      rfl
    · exact BirthDeathSanity.deathMap_mem_bracketPiece D hz
  | saddle D c o o' ho =>
    refine map_le_of_card (fun ε => ?_) (fun i j z hz => ?_) i j
    · exact card_sign_resolve_eq o o' (funext fun d => ho d.1 d.2) ε
    · exact SaddleSanity.saddleMap_mem_bracketPiece D c hz
  | conj φ ψ hφ hψ _ ih =>
    rw [Submodule.map_comp, Submodule.map_comp]
    exact (Submodule.map_mono ((Submodule.map_mono
      ((isGradedChainMap_isotopyMap φ hφ).2 i j)).trans ih)).trans
        ((isGradedChainMap_isotopyMap ψ hψ).2 _ _)

/-- Law. The map of an isotopy is bijective, that of a birth is injective and that of a death is
surjective. -/
theorem injective_surjective {k : MoveKind}
    {f : (EnhancedState X.1 → R) →ₗ[R] (EnhancedState Y.1 → R)} (h : IsStepMap R k X Y f) :
    (k = .isotopy ∨ k = .birth → Function.Injective f) ∧
      (k = .isotopy ∨ k = .death → Function.Surjective f) := by
  induction h with
  | isotopy φ =>
    exact ⟨fun _ => (bijective_isotopyMap φ).1, fun _ => (bijective_isotopyMap φ).2⟩
  | birth D => exact ⟨fun _ => BirthDeathSanity.birthMap_injective R D, by simp⟩
  | death D => exact ⟨by simp, fun _ => BirthDeathSanity.deathMap_surjective R D⟩
  | conj φ ψ _ _ _ ih =>
    simp only [LinearMap.coe_comp]
    exact ⟨fun hk => (bijective_isotopyMap ψ).1.comp ((ih.1 hk).comp (bijective_isotopyMap φ).1),
      fun hk => (bijective_isotopyMap ψ).2.comp ((ih.2 hk).comp (bijective_isotopyMap φ).2)⟩
  | _ => simp

/-- The enhanced state with the `0`-smoothing at every crossing and the label `b` on every circle,
where `false` stands for `1` and `true` for `x`. -/
def constState (D : PD) (b : Bool) : EnhancedState D := ⟨fun _ => false, fun _ => b⟩

/-- An isotopy keeps the coefficient at such an enhanced state. -/
theorem isotopyMap_constState {D D' : PD} (φ : CodeIsotopy D D') (z : EnhancedState D → R)
    (b : Bool) : isotopyMap R φ z (constState D' b) = z (constState D b) := by
  have h : carry φ (constState D b) = constState D' b :=
    (carries_iff φ _ _).1 ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  rw [← h, isotopyMap_apply]
  simp [constState, reorderSign, inversions]

/-- The birth of a circle gives it the label `1`. -/
theorem birth_constState {f : (EnhancedState X.1 → R) →ₗ[R] (EnhancedState Y.1 → R)}
    (h : IsStepMap R .birth X Y f) (z : EnhancedState X.1 → R) :
    f z (constState Y.1 false) = z (constState X.1 false) ∧ f z (constState Y.1 true) = 0 := by
  generalize hk : MoveKind.birth = k at h
  induction h with
  | birth D =>
    rw [BirthDeathSanity.birthMap_apply, BirthDeathSanity.birthMap_apply]
    exact ⟨rfl, rfl⟩
  | conj φ ψ _ _ _ ih =>
    simp only [LinearMap.comp_apply, isotopyMap_constState]
    rw [(ih _ hk).1, (ih _ hk).2, isotopyMap_constState]
    exact ⟨rfl, rfl⟩
  | _ => cases hk

/-- The death of a circle sends its label `x` to `1`. -/
theorem death_constState {f : (EnhancedState X.1 → R) →ₗ[R] (EnhancedState Y.1 → R)}
    (h : IsStepMap R .death X Y f) (z : EnhancedState X.1 → R) :
    f z (constState Y.1 true) = z (constState X.1 true) := by
  generalize hk : MoveKind.death = k at h
  induction h with
  | death D =>
    rw [BirthDeathSanity.deathMap_apply]
    exact congrArg z (constState D.addLoop true).addLoop_removeLoop
  | conj φ ψ _ _ _ ih =>
    simp only [LinearMap.comp_apply, isotopyMap_constState]
    rw [ih _ hk, isotopyMap_constState]
  | _ => cases hk

/-- Value. The birth of a round circle on the empty diagram has the map `1 ↦ 1` and no other one. -/
theorem isStepMap_birth_iff (o : Example.empty.Orientation) (o' : Example.empty.addLoop.Orientation)
    (f : (EnhancedState Example.empty → ℤ) →ₗ[ℤ] (EnhancedState Example.empty.addLoop → ℤ)) :
    IsStepMap ℤ .birth ⟨_, o⟩ ⟨_, o'⟩ f ↔
      ∀ z, f z (constState _ false) = z (constState _ false) ∧ f z (constState _ true) = 0 := by
  have h' := IsStepMap.birth (R := ℤ) _ o o' (funext fun d => d.1.elim0) fun l => l.elim0
  have key : ∀ S : EnhancedState Example.empty.addLoop,
      S = constState _ false ∨ S = constState _ true := by decide
  refine ⟨fun h => birth_constState h, fun h => ?_⟩
  convert h'
  refine LinearMap.ext fun z => funext fun S => ?_
  obtain rfl | rfl := key S
  · exact (h z).1.trans (birth_constState h' z).1.symm
  · exact (h z).2.trans (birth_constState h' z).2.symm

/-- Value. The death of a round circle has the map `1 ↦ 0`, `x ↦ 1` and no other one. -/
theorem isStepMap_death_iff (o : Example.empty.Orientation) (o' : Example.empty.addLoop.Orientation)
    (f : (EnhancedState Example.empty.addLoop → ℤ) →ₗ[ℤ] (EnhancedState Example.empty → ℤ)) :
    IsStepMap ℤ .death ⟨_, o'⟩ ⟨_, o⟩ f ↔
      ∀ z, f z (constState _ true) = z (constState _ true) := by
  have h' := IsStepMap.death (R := ℤ) _ o o' (funext fun d => d.1.elim0) fun l => l.elim0
  have key : ∀ S : EnhancedState Example.empty, S = constState _ true := by decide
  refine ⟨fun h => death_constState h, fun h => ?_⟩
  convert h'
  refine LinearMap.ext fun z => funext fun S => ?_
  rw [key S, h z, death_constState h' z]

/-- The multiplication of the labels of two circles: the label `x` comes from `x ⊗ 1` and `1 ⊗ x`,
the label `1` from `1 ⊗ 1`. -/
def merge : (EnhancedState (kink.resolve (0 : Fin 1) false) → ℤ) →ₗ[ℤ]
    (EnhancedState (kink.resolve (0 : Fin 1) true) → ℤ) :=
  LinearMap.pi fun S => if S.label (Sum.inr (0 : Fin 1)) = true then
    LinearMap.proj ⟨fun c => c.elim0, Sum.elim (fun _ => true) fun l : Fin 2 => l = 0⟩ +
      LinearMap.proj ⟨fun c => c.elim0, Sum.elim (fun _ => true) fun l : Fin 2 => l = 1⟩
    else LinearMap.proj ⟨fun c => c.elim0, fun _ => false⟩

set_option maxRecDepth 100000 in
/-- Value. The saddle that joins two round circles has the map `m` that multiplies their labels. -/
theorem isStepMap_merge (o o') : IsStepMap ℤ .saddle ⟨_, o⟩ ⟨_, o'⟩ merge := by
  have h : merge = saddleMap ℤ kink (0 : Fin 1) := by
    apply CurlMapSanity.eq_of_forall_basis
    decide +kernel
  rw [h]
  exact .saddle kink (0 : Fin 1) o o' (fun k => k.elim0) fun l => l.elim0

/-- The comultiplication of the label of a circle: `1 ⊗ x` and `x ⊗ 1` have the coefficient of `1`,
`x ⊗ x` that of `x` and `1 ⊗ 1` the coefficient zero. -/
def split : (EnhancedState (kinkNeg.resolve (0 : Fin 1) false) → ℤ) →ₗ[ℤ]
    (EnhancedState (kinkNeg.resolve (0 : Fin 1) true) → ℤ) :=
  LinearMap.pi fun S =>
    if S.label (Sum.inr (0 : Fin 2)) = true ∧ S.label (Sum.inr (1 : Fin 2)) = true then
      LinearMap.proj ⟨fun c => c.elim0, fun _ => true⟩
    else if S.label (Sum.inr (0 : Fin 2)) = S.label (Sum.inr (1 : Fin 2)) then 0
    else LinearMap.proj ⟨fun c => c.elim0, fun _ => false⟩

set_option maxRecDepth 100000 in
/-- Value. The saddle that splits a round circle has the map `Δ`. -/
theorem isStepMap_split (o o') : IsStepMap ℤ .saddle ⟨_, o⟩ ⟨_, o'⟩ split := by
  have h : split = saddleMap ℤ kinkNeg (0 : Fin 1) := by
    apply CurlMapSanity.eq_of_forall_basis
    decide +kernel
  rw [h]
  exact .saddle kinkNeg (0 : Fin 1) o o' (fun k => k.elim0) fun l => l.elim0

/-- Non-example. The identity is not the map of a step from the Hopf link diagram with positive
crossings to the same diagram with the direction of one component reversed. -/
theorem not_isStepMap_id (k : MoveKind) :
    ¬ IsStepMap ℤ k ⟨hopf, hopfOrientation⟩ ⟨hopf, hopfOrientationNeg⟩ LinearMap.id := by
  intro h
  let S : EnhancedState hopf := constState hopf false
  have hS : Pi.basisFun ℤ _ S ∈ bigradedCochains ℤ hopf hopfOrientation
      (S.homologicalDegree hopfOrientation) (S.quantumDegree hopfOrientation) :=
    ⟨Submodule.subset_span ⟨S, rfl, rfl⟩, Submodule.subset_span ⟨S, rfl, rfl⟩⟩
  have h1 := (mem_bigradedCochains_iff _).1 (map_bigradedCochains_le h _ _ ⟨_, hS, rfl⟩) S (by simp)
  exact absurd h1.1 (by decide)

/-- Property. Only a Reidemeister move changes the number of crossings. -/
theorem numCrossings_eq {k : MoveKind} {f : (EnhancedState X.1 → R) →ₗ[R] (EnhancedState Y.1 → R)}
    (h : IsStepMap R k X Y f) (hk : k ≠ .reidemeister) : Y.1.numCrossings = X.1.numCrossings := by
  have card : ∀ {D D' : PD} (_ : CodeIsotopy D D'), D'.numCrossings = D.numCrossings :=
    fun φ => by simpa using (Fintype.card_congr φ.crossing).symm
  induction h with
  | isotopy φ => exact card φ
  | conj φ ψ _ _ _ ih => rw [card ψ, ih hk, ← card φ]
  | move | inverseMove => exact absurd rfl hk
  | _ => rfl

end Published3.Khovanov.StepMapSanity
