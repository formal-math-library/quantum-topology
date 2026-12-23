/-
Tests for the universal construction on decorated cobordisms.
-/
import Canon.AlgebraicTopology.TQFT.NonSemisimple.UniversalConstruction
import Canon.DGGPR.DecoratedCobordism.Sanity
import Canon.Lemmas.CGP.PresentationDiffeomorphic
import Canon.Lemmas.DGGPR.ComponentProduct
import Canon.Lemmas.DGGPR.EmptyTheory
import Canon.Lemmas.DGGPR.LawsHold
import Canon.Lemmas.DGGPR.OneSidedTheory
import Canon.Lemmas.DGGPR.OrderedColours
import Canon.Lemmas.DGGPR.SmallTheory
import Canon.Lemmas.FrobeniusSchur.Bantay
import Canon.Lemmas.SkeinStructure.Interface.IsGraphInvariant
import Canon.Lemmas.SkeinStructure.Interface.UniversalConstruction
import Canon.Lemmas.StatementNotions.DGGPR.GluingTarget
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.ReshetikhinTuraev.GraphTQFT
import Canon.ReshetikhinTuraev.UniversalConstruction
import Canon.DGGPR.UniversalConstruction

/-!
# Tests for the universal construction

* Examples: on the invariant that is `1` on the closed cobordisms without points and `0` on the
  others, the theory of the cobordisms without points; on the invariant `1`, a line for every
  surface with a filling and a cofilling, so also for the sphere.
* What fails: lines with maps that vanish into surfaces with points (the classes do not span) or
  out of them (the kernel is not the radical), a space with a summand that no class reaches,
  a line of classes whose pairings vanish, maps
  that double the classes, and the wrong invariant.
* The construction is determined by the invariant: two of them have isomorphic spaces, by the
  isomorphism that takes classes to classes, and these isomorphisms commute with all the maps.
* The pairing: composites exist and all have one number, so the radical may be read on any choice
  of them; on the empty surface it is the kernel of the invariant, the empty cobordism has the
  number `1`, and the invariant `0` has no construction.
* The source's case: the construction on the Reshetikhin–Turaev invariant of a modular category,
  such as the semion category; conversely a Reshetikhin–Turaev theory is the construction on a
  function with the numbers of the modular category on connected cobordisms.
* The quotient by the right radical, written out for any function `τ` of closed cobordisms: every
  universal construction is one, and one on an invariant that is multiplicative and `1` on the
  empty cobordism is a universal construction, as for the anomaly `d ^ n` in the weight `n`.
* The invariant of a universal construction is multiplicative, and composites go to composites of
  the maps.
* Agreement with `UniversalConstruction.space`: the quotient by the right kernel of the matrix
  of those numbers.
* Agreement with `DGGPR.IsUniversalConstruction`: for a functor, where the admissible cobordisms
  span and separate, all cobordisms give the universal construction.
-/

noncomputable section

universe w v u

namespace ReshetikhinTuraev.UniversalConstructionTest

open CategoryTheory MonoidalCategory BordismB DGGPR
open SmallTheory

section Examples

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Example: the theory of the cobordisms without points is the universal construction on the
invariant that sees only whether there are points. -/
theorem isUniversalConstruction_emptyTheory :
    IsUniversalConstruction ℂ (C := C) emptyValue EmptyTheory.obj EmptyTheory.map
      EmptyTheory.unit :=
  SkeinStructure.GraphBasis.IsUniversalConstruction.intro EmptyTheory.isGraphFunctor
    map_closed_emptyTheory EmptyTheory.span_eq_top EmptyTheory.eq_zero_of_forall

/-- What fails: twice that invariant, although its pairing has the same radical. -/
theorem not_isUniversalConstruction_double :
    ¬ IsUniversalConstruction ℂ (C := C) (fun X => 2 * emptyValue X) EmptyTheory.obj
      EmptyTheory.map EmptyTheory.unit := by
  intro h
  have h1 := (map_closed_emptyTheory (DecoratedCobordism.ofIsEmpty
    (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty 0)).symm.trans
      (h.map_closed _)
  have h0 : IsEmpty (DecoratedCobordism.ofIsEmpty (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty 0).toBordismB.carrier := inferInstance
  rw [show emptyValue (DecoratedCobordism.ofIsEmpty (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty 0) = 1 from if_pos h0] at h1
  have h2 := congrArg (fun f : 𝟙_ (ModuleCat.{0} ℂ) ⟶ 𝟙_ (ModuleCat.{0} ℂ) => f.hom (1 : ℂ)) h1
  simp at h2
  norm_num at h2

end Examples

section Constant

open OneSided (Colours)

/-- The value of a combination of fillings is the sum of its coefficients. -/
theorem cobordismVector_const (c : ℂ) {S : DecoratedSurface Colours}
    (a : DecoratedCobordism DecoratedSurface.empty S →₀ ℂ) (h : PLift (Bounds S)) :
    cobordismVector ℂ (constMap c) constUnit S a h = a.sum fun _ z => z := by
  rw [cobordismVector, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum]
  refine (Finset.sum_apply h _ _).trans (Finset.sum_congr rfl fun H _ => ?_)
  exact (congrArg (a H * ·) (vector_const c H h)).trans (mul_one _)

/-- Example: the universal construction on the invariant `1` has a line for every surface that
bounds, such as the sphere. -/
theorem isUniversalConstruction_const :
    IsUniversalConstruction ℂ (fun _ => (1 : ℂ)) constObj (constMap 1) constUnit where
  surjective_vector S x := by
    classical
    by_cases hS : Bounds S
    · obtain ⟨H⟩ := hS.1
      refine ⟨Finsupp.single H (x ⟨hS⟩), funext fun h => ?_⟩
      rw [cobordismVector_const, Finsupp.sum_single_index rfl]
    · exact ⟨0, funext fun h => absurd h.down hS⟩
  vector_eq_zero_iff S a := by
    constructor
    · intro ha N X hX
      classical
      by_cases hS : Nonempty (DecoratedCobordism DecoratedSurface.empty S)
      · have h1 : (a.sum fun _ z => z) = 0 :=
          (cobordismVector_const 1 a ⟨hS, ⟨N⟩⟩).symm.trans (congrFun ha _)
        simpa [Finsupp.linearCombination_apply] using h1
      · have : IsEmpty (DecoratedCobordism DecoratedSurface.empty S) := not_nonempty_iff.1 hS
        simp [Subsingleton.elim a 0]
    · intro ha
      funext h
      obtain ⟨N⟩ := h.down.2
      choose X hX using fun H : DecoratedCobordism DecoratedSurface.empty S =>
        DecoratedCobordism.exists_isGluing H N
      refine (cobordismVector_const 1 a h).trans ?_
      change (a.sum fun _ z => z) = (0 : ℂ)
      simpa [Finsupp.linearCombination_apply] using ha N X hX
  map_vector {S T} H M X _ := by
    classical
    funext h
    obtain ⟨N⟩ := h.down.2
    obtain ⟨Y, -⟩ := DecoratedCobordism.exists_isGluing M N
    have hS : Bounds S := ⟨⟨H⟩, ⟨Y⟩⟩
    rw [vector_const]
    change (if IsEmpty S.surface.carrier then (1 : ℂ) else 1) *
      (if hb : Bounds S then (constUnit.hom ≫ constMap 1 H).hom (1 : ℂ) ⟨hb⟩ else 0) = 1
    rw [ite_self, one_mul, dif_pos hS, vector_const]
  map_closed X := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change (constUnit.hom ≫ constMap 1 X).hom (1 : ℂ) ⟨bounds_empty⟩ = (1 : ℂ) • (1 : ℂ)
    rw [vector_const, one_smul]

/-- The space of the sphere in this theory is not zero. -/
theorem exists_nontrivial_const :
    ∃ S : DecoratedSurface Colours, Nonempty S.surface.carrier ∧ Nontrivial (constObj S) := by
  obtain ⟨S, hne, h1, h2⟩ := OneSided.exists_sphere
  refine ⟨S, hne, nontrivial_of_ne (fun _ => (1 : ℂ)) (fun _ => (0 : ℂ)) fun h => ?_⟩
  exact one_ne_zero (congrFun h ⟨h1, h2⟩)

/-- What fails: the maps out of surfaces with points double the classes. -/
theorem not_isUniversalConstruction_doubleMap :
    ¬ IsUniversalConstruction ℂ (fun _ => (1 : ℂ)) constObj (constMap 2) constUnit := by
  classical
  intro h
  obtain ⟨S, hne, ⟨H⟩, ⟨N⟩⟩ := OneSided.exists_sphere
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing H N
  have h1 := congrFun (h.map_vector H N X hX) ⟨bounds_empty⟩
  rw [vector_const] at h1
  change (if IsEmpty S.surface.carrier then (1 : ℂ) else 2) *
    (if hb : Bounds S then (constUnit.hom ≫ constMap 2 H).hom (1 : ℂ) ⟨hb⟩ else 0) = 1 at h1
  rw [if_neg (not_isEmpty_iff.2 hne), dif_pos ⟨⟨H⟩, ⟨N⟩⟩, vector_const] at h1
  norm_num at h1

end Constant

section Failures

open OneSided (Colours)

/-- What fails: a summand that no class reaches, killed by all cobordisms. -/
theorem not_isUniversalConstruction_junk :
    ¬ IsUniversalConstruction ℂ emptyValue junkObj junkMap junkUnit := by
  intro h
  obtain ⟨S, hne, -⟩ := OneSided.exists_sphere
  obtain ⟨c, hc⟩ := h.surjective_vector S (0, fun _ => (1 : ℂ))
  have h2 : (cobordismVector ℂ junkMap junkUnit S c).2 = 0 := by
    rw [cobordismVector, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Prod.snd_sum.trans (Finset.sum_eq_zero fun H _ => ?_)
    exact smul_zero _
  rw [hc] at h2
  exact one_ne_zero (α := ℂ) (congrFun h2 ⟨not_isEmpty_iff.2 hne⟩)

variable (τ : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface Colours)
  DecoratedSurface.empty → ℂ)

/-- What fails, whatever the invariant: lines with zero maps into surfaces with points, so that
no class reaches the line of the sphere. -/
theorem not_isUniversalConstruction_target :
    ¬ IsUniversalConstruction ℂ τ OneSided.targetObj OneSided.targetMap OneSided.targetUnit := by
  intro h
  obtain ⟨S, hne, -, hcob⟩ := OneSided.exists_sphere
  have hS : ¬ IsEmpty S.surface.carrier := not_isEmpty_iff.2 hne
  have h1 := SkeinStructure.GraphBasis.IsUniversalConstruction.span_fillings h S
  rw [Submodule.span_eq_bot.2 (by
    rintro _ ⟨M, rfl⟩
    funext _
    exact dif_neg fun h => hS h.1)] at h1
  let g : OneSided.targetObj S := fun _ => (1 : ℂ)
  have h2 : g ∈ (⊥ : Submodule ℂ (OneSided.targetObj S)) := by
    rw [h1]
    exact Submodule.mem_top
  exact one_ne_zero (α := ℂ)
    (congrFun ((Submodule.mem_bot (M := OneSided.targetObj S) ℂ).1 h2) ⟨hcob⟩)

/-- What fails, whatever the invariant: lines with zero maps out of surfaces with points, so that
the line of the sphere is killed by all cobordisms. -/
theorem not_isUniversalConstruction_source :
    ¬ IsUniversalConstruction ℂ τ OneSided.sourceObj OneSided.sourceMap OneSided.sourceUnit := by
  intro h
  obtain ⟨S, hne, hcob, -⟩ := OneSided.exists_sphere
  have hS : ¬ IsEmpty S.surface.carrier := not_isEmpty_iff.2 hne
  have h2 := SkeinStructure.GraphBasis.IsUniversalConstruction.separates h (S := S)
    (fun _ => (1 : ℂ)) fun N => funext fun _ => dif_neg hS
  exact one_ne_zero (α := ℂ) (congrFun h2 ⟨hcob⟩)

end Failures

section Radical

open OrderedColours

/-- What fails: a line that the classes span on a surface whose fillings pair to nothing, since
no cobordism leads from it to the empty surface. -/
theorem not_isUniversalConstruction_filling :
    ¬ IsUniversalConstruction ℂ (fun _ => (1 : ℂ)) fillObj fillMap fillUnit := by
  intro h
  obtain ⟨H⟩ := exists_filling
  have h0 := (h.vector_eq_zero_iff pointedSphere (Finsupp.single H 1)).2
    fun N => isEmpty_cofilling.elim N
  rw [cobordismVector, Finsupp.linearCombination_single, one_smul] at h0
  exact one_ne_zero (α := ℂ) ((vector_fill H ⟨⟨H⟩⟩).symm.trans (congrFun h0 _))

end Radical

section Properties

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]
  {τ : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}
  {obj obj' : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {map' : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj' S ⟶ obj' T)}
  {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  {u' : 𝟙_ (ModuleCat.{w} k) ≅ obj' DecoratedSurface.empty}

/-- Only zero is killed by all cobordisms into the empty surface. -/
theorem eq_zero_of_forall (h : IsUniversalConstruction k τ obj map u) (S : DecoratedSurface C)
    (x : obj S) (hx : ∀ N : DecoratedCobordism S DecoratedSurface.empty, (map N).hom x = 0) :
    x = 0 :=
  SkeinStructure.GraphBasis.IsUniversalConstruction.separates h x hx

/-- Linear forms are determined by their values on the classes of cobordisms. -/
theorem eq_of_forall (h : IsUniversalConstruction k τ obj map u) (S : DecoratedSurface C)
    (f g : obj S →ₗ[k] k) (hfg : ∀ M : DecoratedCobordism DecoratedSurface.empty S,
      f ((u.hom ≫ map M).hom (1 : k)) = g ((u.hom ≫ map M).hom (1 : k))) : f = g :=
  LinearMap.ext_on (SkeinStructure.GraphBasis.IsUniversalConstruction.span_fillings h S)
    fun _ ⟨M, hM⟩ => hM ▸ hfg M

/-- The invariant determines the spaces: two universal constructions on one invariant have
isomorphic spaces, classes going to classes. -/
theorem exists_linearEquiv (h : IsUniversalConstruction k τ obj map u)
    (h' : IsUniversalConstruction k τ obj' map' u') (S : DecoratedSurface C) :
    ∃ e : obj S ≃ₗ[k] obj' S, ∀ H : DecoratedCobordism DecoratedSurface.empty S,
      e ((u.hom ≫ map H).hom (1 : k)) = (u'.hom ≫ map' H).hom (1 : k) := by
  have hker : LinearMap.ker (cobordismVector k map u S) =
      LinearMap.ker (cobordismVector k map' u' S) := Submodule.ext fun c => by
    rw [LinearMap.mem_ker, LinearMap.mem_ker, h.vector_eq_zero_iff, h'.vector_eq_zero_iff]
  let e := ((cobordismVector k map u S).quotKerEquivOfSurjective (h.surjective_vector S)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hker ≪≫ₗ
      (cobordismVector k map' u' S).quotKerEquivOfSurjective (h'.surjective_vector S)
  refine ⟨e, fun H => ?_⟩
  have h1 : cobordismVector k map u S (Finsupp.single H 1) = (u.hom ≫ map H).hom (1 : k) := by
    simp [cobordismVector]
  have h2 : ((cobordismVector k map u S).quotKerEquivOfSurjective (h.surjective_vector S)).symm
      (cobordismVector k map u S (Finsupp.single H 1)) =
      Submodule.Quotient.mk (Finsupp.single H 1) := by
    rw [LinearEquiv.symm_apply_eq]
    simp
  rw [← h1, LinearEquiv.trans_apply, LinearEquiv.trans_apply, h2, Submodule.quotEquivOfEq_mk]
  change cobordismVector k map' u' S (Finsupp.single H 1) = _
  simp [cobordismVector]

/-- Agreement with `DGGPR.IsUniversalConstruction`: for a functor, where the admissible
cobordisms span and separate, all cobordisms give the universal construction. -/
theorem of_admissible {objF : DecoratedSurface C → FGModuleCat.{w} k}
    {mapF : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (objF S ⟶ objF T)}
    {ε : 𝟙_ (FGModuleCat.{w} k) ≅ objF DecoratedSurface.empty}
    {μ : ∀ S T : DecoratedSurface C, (objF S).obj ⊗ (objF T).obj ≅ (objF (S.sum T)).obj}
    (h : DGGPR.IsUniversalConstruction objF (fun M _ => mapF M) ε)
    (hfun : IsGraphFunctor (fun S => (objF S).obj) (fun M => (mapF M).hom) μ
      ((forget₂ (FGModuleCat.{w} k) (ModuleCat.{w} k)).mapIso ε))
    (hτ : ∀ X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty,
      ((forget₂ (FGModuleCat.{w} k) (ModuleCat.{w} k)).mapIso ε).hom ≫ (mapF X).hom ≫
        ((forget₂ (FGModuleCat.{w} k) (ModuleCat.{w} k)).mapIso ε).inv =
          τ X • 𝟙 (𝟙_ (ModuleCat.{w} k))) :
    IsUniversalConstruction k τ (fun S => (objF S).obj) (fun M => (mapF M).hom)
      ((forget₂ (FGModuleCat.{w} k) (ModuleCat.{w} k)).mapIso ε) :=
  SkeinStructure.GraphBasis.IsUniversalConstruction.intro hfun hτ
    (fun S => eq_top_iff.2 ((h S).1.ge.trans (Submodule.span_mono fun x hx => by
      obtain ⟨M, -, rfl⟩ := hx
      exact ⟨M, rfl⟩)))
    fun S x hx => (h S).2 x fun N _ => hx N

end Properties

section Between

open OneSided (Colours)
open SmallTheory

open Classical in
/-- The lines of the constant theory with zero maps between two surfaces with points. -/
def betweenMap {S T : DecoratedSurface Colours} (M : DecoratedCobordism S T) :
    constObj S ⟶ constObj T :=
  if IsEmpty S.surface.carrier ∨ IsEmpty T.surface.carrier then constMap 1 M else 0

/-- What fails: maps that act by gluing only into the empty surface. -/
theorem not_isUniversalConstruction_between :
    ¬ IsUniversalConstruction ℂ (fun _ => (1 : ℂ)) constObj betweenMap constUnit := by
  classical
  intro h
  obtain ⟨S, hne, ⟨H⟩, ⟨N⟩⟩ := OneSided.exists_sphere
  obtain ⟨M, -⟩ := DecoratedCobordism.exists_isGluing N H
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing H M
  have hS : ¬ IsEmpty S.surface.carrier := not_isEmpty_iff.2 hne
  have hvec : ∀ K : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface Colours) S,
      betweenMap K = constMap 1 K := fun K => if_pos (Or.inl (inferInstanceAs
        (IsEmpty (DecoratedSurface.empty : DecoratedSurface Colours).surface.carrier)))
  have h1 := congrFun (h.map_vector H M X hX) ⟨⟨H⟩, ⟨N⟩⟩
  rw [hvec X, vector_const, show betweenMap M = 0 from if_neg (by tauto)] at h1
  exact zero_ne_one (α := ℂ) h1

end Between

section Pairing

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]
  {τ : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}
  {obj obj' : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {map' : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj' S ⟶ obj' T)}
  {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  {u' : 𝟙_ (ModuleCat.{w} k) ≅ obj' DecoratedSurface.empty}

/-- Every cofilling has composites with all the fillings, so it always enters the radical. -/
theorem exists_composites {S : DecoratedSurface C}
    (N : DecoratedCobordism S DecoratedSurface.empty) :
    ∃ X : DecoratedCobordism DecoratedSurface.empty S →
      DecoratedCobordism DecoratedSurface.empty DecoratedSurface.empty,
      ∀ H, DecoratedCobordism.IsGluing H N (X H) :=
  ⟨fun H => (DecoratedCobordism.exists_isGluing H N).choose,
    fun H => (DecoratedCobordism.exists_isGluing H N).choose_spec⟩

/-- All composites of a filling and a cofilling have one number: the pairing does not depend on
the representative. -/
theorem apply_eq_of_isGluing (h : IsUniversalConstruction k τ obj map u)
    {S : DecoratedSurface C} {H : DecoratedCobordism DecoratedSurface.empty S}
    {N : DecoratedCobordism S DecoratedSurface.empty}
    {X X' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty}
    (hX : H.IsGluing N X) (hX' : H.IsGluing N X') : τ X = τ X' := by
  have e := (h.map_vector H N X hX).symm.trans (h.map_vector H N X' hX')
  rw [SkeinStructure.GraphBasis.vector_closed (h.map_closed X),
    SkeinStructure.GraphBasis.vector_closed (h.map_closed X')] at e
  exact smul_left_injective k SkeinStructure.GraphBasis.unit_vector_ne_zero e

/-- The radical with a choice of composites for every cofilling is the same. -/
theorem cobordismVector_eq_zero_iff_exists (h : IsUniversalConstruction k τ obj map u)
    (S : DecoratedSurface C) (c : DecoratedCobordism DecoratedSurface.empty S →₀ k) :
    cobordismVector k map u S c = 0 ↔ ∀ N : DecoratedCobordism S DecoratedSurface.empty,
      ∃ X : DecoratedCobordism DecoratedSurface.empty S →
        DecoratedCobordism DecoratedSurface.empty DecoratedSurface.empty,
        (∀ H, DecoratedCobordism.IsGluing H N (X H)) ∧
          Finsupp.linearCombination k (τ ∘ X) c = 0 := by
  refine ⟨fun hc N => ?_, fun hc => (h.vector_eq_zero_iff S c).2 fun N X hX => ?_⟩
  · obtain ⟨X, hX⟩ := exists_composites N
    exact ⟨X, hX, (h.vector_eq_zero_iff S c).1 hc N X hX⟩
  · obtain ⟨X', hX', h'⟩ := hc N
    rwa [show τ ∘ X = τ ∘ X' from funext fun H => apply_eq_of_isGluing h (hX H) (hX' H)]

/-- The space of the empty surface is the free space modulo the kernel of the invariant. -/
theorem cobordismVector_empty (h : IsUniversalConstruction k τ obj map u)
    (c : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty →₀ k) :
    cobordismVector k map u DecoratedSurface.empty c =
      Finsupp.linearCombination k τ c • u.hom.hom (1 : k) := by
  rw [cobordismVector, funext fun H => SkeinStructure.GraphBasis.vector_closed (h.map_closed H)]
  simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_smul, mul_smul]

/-- The empty cobordism of weight zero is a unit on the right for closed cobordisms. -/
theorem isGluing_ofIsEmpty_right
    (M : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty) :
    M.IsGluing (DecoratedCobordism.ofIsEmpty DecoratedSurface.empty DecoratedSurface.empty 0)
      M := by
  obtain ⟨β, hβ, -⟩ := (DecoratedSurface.empty : DecoratedSurface C).surface
    |>.exists_isIntersectionForm_isLagrangian_of_isEmpty ⊥
  refine ⟨id, fun w => isEmptyElim w, ?_, ?_, ?_, ?_, β, hβ, ?_⟩
  · exact BordismB.IsGluing.mk continuous_id (continuous_of_const fun w => isEmptyElim w)
      Function.injective_id (fun w => isEmptyElim w) (by simp)
      (fun _ w => isEmptyElim w)
      (fun w _ => (Diffeomorph.refl _ _ _).isLocalDiffeomorph w)
      (fun w _ => M.toBordismB.orientation.preservesAt_id w)
      (fun w => isEmptyElim w) (fun w => isEmptyElim w) (fun y => isEmptyElim y)
      ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩
  · ext x
    simp [DecoratedCobordism.ofIsEmpty]
  · ext z
    simp [BordismFigure.map]
  · ext z
    simp only [BordismFigure.map, Set.mem_union, Set.mem_image]
    constructor
    · exact fun h => Or.inl ⟨z, h, rfl⟩
    · rintro (⟨w, hw, rfl⟩ | ⟨w, -, -⟩)
      · exact hw
      · exact isEmptyElim (w.1 ⟨(0, 0), by simp [RibbonGraphB.unitSquare]⟩)
  · have := AlgebraicTopology.subsingleton_singularCohomology_of_isEmpty (R := ℝ) (A := ℝ)
      (X := (DecoratedSurface.empty : DecoratedSurface C).surface.carrier) 1
    rw [LinearMap.BilinForm.maslovIndex_of_subsingleton, sub_zero]
    exact (add_zero _).symm

/-- The empty closed cobordism of weight zero has the number `1`. -/
theorem apply_ofIsEmpty_eq_one (h : IsUniversalConstruction k τ obj map u) :
    τ (DecoratedCobordism.ofIsEmpty DecoratedSurface.empty DecoratedSurface.empty 0) = 1 := by
  set E := DecoratedCobordism.ofIsEmpty (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty 0
  have key : (map E).hom = (LinearMap.id : obj DecoratedSurface.empty →ₗ[k] _) := by
    refine LinearMap.ext_on
      (SkeinStructure.GraphBasis.IsUniversalConstruction.span_fillings h _) ?_
    rintro _ ⟨X, rfl⟩
    exact h.map_vector X E X (isGluing_ofIsEmpty_right X)
  have e : (u.hom ≫ map E).hom (1 : k) = u.hom.hom (1 : k) := by
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, key]
    rfl
  rw [SkeinStructure.GraphBasis.vector_closed (h.map_closed E)] at e
  conv_rhs at e => rw [← one_smul k (u.hom.hom (1 : k))]
  exact smul_left_injective k SkeinStructure.GraphBasis.unit_vector_ne_zero e

/-- Diffeomorphic closed cobordisms have one number. -/
theorem apply_eq_of_isDiffeomorphic (h : IsUniversalConstruction k τ obj map u)
    {X X' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty} (hX : X.IsDiffeomorphic X') : τ X = τ X' :=
  apply_eq_of_isGluing h (isGluing_ofIsEmpty_right X)
    (StatementNotions.DGGPR.isGluing_of_isDiffeomorphic (isGluing_ofIsEmpty_right X) hX)

/-- The invariant is multiplicative on closed cobordisms. -/
theorem apply_eq_mul (h : IsUniversalConstruction k τ obj map u)
    {M N X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty} (hX : M.IsGluing N X) : τ X = τ N * τ M := by
  have e := h.map_vector M N X hX
  rw [SkeinStructure.GraphBasis.vector_closed (h.map_closed M), map_smul,
    show (map N).hom (u.hom.hom (1 : k)) = (u.hom ≫ map N).hom (1 : k) from rfl,
    SkeinStructure.GraphBasis.vector_closed (h.map_closed N),
    SkeinStructure.GraphBasis.vector_closed (h.map_closed X), smul_smul, mul_comm] at e
  exact (smul_left_injective k SkeinStructure.GraphBasis.unit_vector_ne_zero e).symm

/-- What fails: the invariant zero has no construction with a line for the empty surface. -/
theorem not_isUniversalConstruction_zero
    (obj : DecoratedSurface C → ModuleCat.{w} k)
    (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
    (u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty) :
    ¬ IsUniversalConstruction k (fun _ => 0) obj map u := by
  intro h
  obtain ⟨c, hc⟩ := h.surjective_vector DecoratedSurface.empty (u.hom.hom (1 : k))
  rw [cobordismVector_empty h] at hc
  refine SkeinStructure.GraphBasis.unit_vector_ne_zero (u := u) (hc.symm.trans ?_)
  simp [Finsupp.linearCombination_apply]

/-- The invariant determines the functor: the isomorphisms that take classes to classes commute
with the maps of all cobordisms. -/
theorem exists_linearEquiv_natural (h : IsUniversalConstruction k τ obj map u)
    (h' : IsUniversalConstruction k τ obj' map' u') :
    ∃ e : ∀ S, obj S ≃ₗ[k] obj' S,
      (∀ S (H : DecoratedCobordism DecoratedSurface.empty S),
        e S ((u.hom ≫ map H).hom (1 : k)) = (u'.hom ≫ map' H).hom (1 : k)) ∧
      ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T) (x : obj S),
        e T ((map M).hom x) = (map' M).hom (e S x) := by
  choose e he using exists_linearEquiv h h'
  refine ⟨e, he, fun {S T} M x => ?_⟩
  have key : (e T).toLinearMap.comp (map M).hom = (map' M).hom.comp (e S).toLinearMap := by
    refine LinearMap.ext_on
      (SkeinStructure.GraphBasis.IsUniversalConstruction.span_fillings h S) ?_
    rintro _ ⟨H, rfl⟩
    obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing H M
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [h.map_vector H M X hX, he, he, h'.map_vector H M X hX]
  exact LinearMap.congr_fun key x

end Pairing

section Quotient

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {τ : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → ℂ}
  {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {u : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}

/-- Agreement with `UniversalConstruction.space`: the space of a surface is the quotient of the
free space by the right kernel of the matrix of the numbers of composites. -/
theorem exists_equiv_space (h : IsUniversalConstruction ℂ τ obj map u) (S : DecoratedSurface C)
    (X : DecoratedCobordism S DecoratedSurface.empty → DecoratedCobordism DecoratedSurface.empty S →
      DecoratedCobordism DecoratedSurface.empty DecoratedSurface.empty)
    (hX : ∀ N H, DecoratedCobordism.IsGluing H N (X N H)) :
    ∃ e : _root_.UniversalConstruction.space (fun N H => τ (X N H)) ≃ₗ[ℂ] obj S,
      ∀ H, e (Submodule.Quotient.mk (Finsupp.single H 1)) = (u.hom ≫ map H).hom (1 : ℂ) := by
  set z := fun N H => τ (X N H)
  have hker : LinearMap.ker (_root_.UniversalConstruction.pairing z).flip =
      LinearMap.ker (cobordismVector ℂ map u S) := by
    ext c
    rw [LinearMap.mem_ker, LinearMap.mem_ker, h.vector_eq_zero_iff]
    constructor
    · intro hc N Y hY
      rw [show τ ∘ Y = z N from funext fun H => apply_eq_of_isGluing h (hY H) (hX N H)]
      simpa [_root_.UniversalConstruction.pairing] using LinearMap.congr_fun hc (Finsupp.single N 1)
    · intro hc
      refine Finsupp.lhom_ext fun N a => ?_
      have := hc N (X N) (hX N)
      simp [_root_.UniversalConstruction.pairing, Function.comp_def, z] at this ⊢
      simp [this]
  refine ⟨Submodule.quotEquivOfEq _ _ hker ≪≫ₗ
    (cobordismVector ℂ map u S).quotKerEquivOfSurjective (h.surjective_vector S), fun H => ?_⟩
  rw [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  change cobordismVector ℂ map u S (Finsupp.single H 1) = _
  simp [cobordismVector]

end Quotient

section GraphInvariant

/-- The source's case: a Reshetikhin–Turaev theory of a modular category is the universal
construction on a function whose values on connected closed cobordisms are the numbers
`τ(M, T, n)` of the category. Such theories exist by `DefectTQFT.RT.exists_isGraphTQFT`. -/
theorem exists_isUniversalConstruction_graphInvariant {k : Type v} [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k} {obj : DecoratedSurface C → ModuleCat.{v} k}
    {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
    {u : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}
    (hZ : IsGraphTQFT k θ D obj map μ u) :
    ∃ τ : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty → k,
      IsUniversalConstruction k τ obj map u ∧
        ∀ X, ConnectedSpace X.toBordismB.carrier →
          ∃ T : RibbonGraphB.InManifold C X.toBordismB.orientation, X.HasClosedGraph T ∧
            (∃ z, IsGraphInvariant k θ D T X.weight z) ∧
              ∀ z, IsGraphInvariant k θ D T X.weight z → τ X = z := by
  refine ⟨_, hZ.2.1, fun X hX => ?_⟩
  obtain ⟨T, hT, hex, hval⟩ := hZ.2.2 X hX
  refine ⟨T, hT, hex, fun z hz => ?_⟩
  have e := congrArg (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k) => f.hom (1 : k))
    (hval z hz)
  simpa using e

end GraphInvariant

section Functoriality

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]
  {τ : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}
  {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}

/-- The construction is a functor: a composite goes to the composite of the maps. -/
theorem map_comp (h : IsUniversalConstruction k τ obj map u) {R S T : DecoratedSurface C}
    {M : DecoratedCobordism R S} {N : DecoratedCobordism S T} {X : DecoratedCobordism R T}
    (hX : M.IsGluing N X) : map X = map M ≫ map N := by
  refine ModuleCat.hom_ext (LinearMap.ext_on
    (SkeinStructure.GraphBasis.IsUniversalConstruction.span_fillings h R) ?_)
  rintro _ ⟨H, rfl⟩
  obtain ⟨Y, hY⟩ := DecoratedCobordism.exists_isGluing H M
  obtain ⟨Z, hZ⟩ := DecoratedCobordism.exists_isGluing Y N
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, h.map_vector H M Y hY, h.map_vector Y N Z hZ,
    h.map_vector H X Z (hY.assoc hX hZ)]

end Functoriality

section Construction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {k : Type (max (max 1 u) v w)} [Field k]

/-- A composite of two cobordisms. -/
def glue {R S T : DecoratedSurface C} (M : DecoratedCobordism R S)
    (N : DecoratedCobordism S T) : DecoratedCobordism R T :=
  (DecoratedCobordism.exists_isGluing M N).choose

/-- The chosen composite is a composite. -/
theorem isGluing_glue {R S T : DecoratedSurface C} (M : DecoratedCobordism R S)
    (N : DecoratedCobordism S T) : M.IsGluing N (glue M N) :=
  (DecoratedCobordism.exists_isGluing M N).choose_spec

variable (τ : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k)

/-- The pairing with one cofilling. -/
def pairWith {S : DecoratedSurface C} (N : DecoratedCobordism S DecoratedSurface.empty) :
    (DecoratedCobordism DecoratedSurface.empty S →₀ k) →ₗ[k] k :=
  Finsupp.linearCombination k fun H => τ (glue H N)

/-- The right radical. -/
def radical (S : DecoratedSurface C) :
    Submodule k (DecoratedCobordism DecoratedSurface.empty S →₀ k) :=
  ⨅ N : DecoratedCobordism S DecoratedSurface.empty, LinearMap.ker (pairWith τ N)

/-- The radical is cut out by all cofillings. -/
theorem mem_radical {S : DecoratedSurface C}
    {c : DecoratedCobordism DecoratedSurface.empty S →₀ k} :
    c ∈ radical τ S ↔ ∀ N, pairWith τ N c = 0 := by
  simp [radical, Submodule.mem_iInf]

/-- The source's construction, word for word and for any function `τ` of closed cobordisms: linear
maps `π` from the free spaces onto the spaces, whose kernels are the right radicals of the pairing
`τ(N ∘ H)`, and cobordisms that act by gluing. No space is compared with the field. -/
structure IsRadicalQuotient (obj : DecoratedSurface C → ModuleCat.{max (max 1 u) v w} k)
    (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
    (π : ∀ S : DecoratedSurface C,
      (DecoratedCobordism DecoratedSurface.empty S →₀ k) →ₗ[k] obj S) : Prop where
  surjective : ∀ S, Function.Surjective (π S)
  ker_eq : ∀ S, LinearMap.ker (π S) = radical τ S
  map_single : ∀ {S T : DecoratedSurface C} (H : DecoratedCobordism DecoratedSurface.empty S)
    (M : DecoratedCobordism S T) (X : DecoratedCobordism DecoratedSurface.empty T),
    H.IsGluing M X → (map M).hom (π S (Finsupp.single H 1)) = π T (Finsupp.single X 1)

/-- Every invariant of closed cobordisms has the quotients by the right radicals. -/
theorem exists_isRadicalQuotient
    (hcongr : ∀ X X', DecoratedCobordism.IsDiffeomorphic X X' → τ X = τ X') :
    ∃ (obj : DecoratedSurface C → ModuleCat.{max (max 1 u) v w} k)
      (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
      (π : ∀ S : DecoratedSurface C,
        (DecoratedCobordism DecoratedSurface.empty S →₀ k) →ₗ[k] obj S),
      IsRadicalQuotient τ obj map π := by
  have hassoc : ∀ {S T : DecoratedSurface C} (H : DecoratedCobordism DecoratedSurface.empty S)
      (M : DecoratedCobordism S T) (Y : DecoratedCobordism DecoratedSurface.empty T),
      H.IsGluing M Y → ∀ N, τ (glue Y N) = τ (glue H (glue M N)) := fun H M Y hY N =>
    hcongr _ _ ((hY.assoc (isGluing_glue M N) (isGluing_glue Y N)).isDiffeomorphic
      (isGluing_glue _ _))
  let L : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T →
      (DecoratedCobordism DecoratedSurface.empty S →₀ k) →ₗ[k]
        (DecoratedCobordism DecoratedSurface.empty T →₀ k) :=
    fun M => Finsupp.lmapDomain k k fun H => glue H M
  have hL : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T) N,
      (pairWith τ N).comp (L M) = pairWith τ (glue M N) := fun M N =>
    Finsupp.lhom_ext fun H a => by
      change pairWith τ N (Finsupp.mapDomain (fun H => glue H M) (Finsupp.single H a)) =
        pairWith τ (glue M N) (Finsupp.single H a)
      rw [Finsupp.mapDomain_single, pairWith, pairWith, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, hassoc H M _ (isGluing_glue H M) N]
  refine ⟨fun S =>
      ModuleCat.of k ((DecoratedCobordism DecoratedSurface.empty S →₀ k) ⧸ radical τ S),
    fun {S T} M => ModuleCat.ofHom ((radical τ S).mapQ (radical τ T) (L M) fun c hc =>
      (mem_radical τ).2 fun N =>
        (LinearMap.congr_fun (hL M N) c).trans ((mem_radical τ).1 hc _)),
    fun S => (radical τ S).mkQ, fun S => (radical τ S).mkQ_surjective,
    fun S => (radical τ S).ker_mkQ, fun {S T} H M X hX => ?_⟩
  change Submodule.Quotient.mk (L M (Finsupp.single H 1)) = Submodule.Quotient.mk _
  refine (Submodule.Quotient.eq _).2 ((mem_radical τ).2 fun N => ?_)
  rw [map_sub, sub_eq_zero]
  simp [L, pairWith, hassoc H M X hX N, hassoc H M _ (isGluing_glue H M) N]

variable {τ} {obj : DecoratedSurface C → ModuleCat.{max (max 1 u) v w} k}
    {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {π : ∀ S : DecoratedSurface C,
      (DecoratedCobordism DecoratedSurface.empty S →₀ k) →ₗ[k] obj S}

/-- A universal construction is the source's, with the projection `H ↦ map H (u 1)`. -/
theorem isRadicalQuotient {u : 𝟙_ (ModuleCat k) ≅ obj DecoratedSurface.empty}
    (h : IsUniversalConstruction k τ obj map u) :
    IsRadicalQuotient τ obj map fun S => cobordismVector k map u S where
  surjective := h.surjective_vector
  ker_eq S := by
    ext c
    rw [LinearMap.mem_ker, mem_radical, h.vector_eq_zero_iff]
    refine ⟨fun hc N => hc N _ fun H => isGluing_glue H N, fun hc N X hX => ?_⟩
    rw [show τ ∘ X = fun H => τ (glue H N) from
      funext fun H => apply_eq_of_isGluing h (hX H) (isGluing_glue H N)]
    exact hc N
  map_single H M X hX := by
    simpa [cobordismVector] using h.map_vector H M X hX

/-- Conversely the source's construction on an invariant that is multiplicative and `1` on the
empty cobordism is a universal construction: the line of the empty surface is no further datum. -/
theorem exists_isUniversalConstruction_of_isRadicalQuotient
    (hcongr : ∀ X X', DecoratedCobordism.IsDiffeomorphic X X' → τ X = τ X')
    (hmul : ∀ M N X, DecoratedCobordism.IsGluing M N X → τ X = τ N * τ M)
    (hone : τ (DecoratedCobordism.ofIsEmpty DecoratedSurface.empty DecoratedSurface.empty 0) = 1)
    (h : IsRadicalQuotient τ obj map π) :
    ∃ u : 𝟙_ (ModuleCat k) ≅ obj DecoratedSurface.empty,
      (∀ S, cobordismVector k map u S = π S) ∧ IsUniversalConstruction k τ obj map u := by
  set E := DecoratedCobordism.ofIsEmpty (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty 0
  have hval : ∀ {S : DecoratedSurface C} {H : DecoratedCobordism DecoratedSurface.empty S}
      {N : DecoratedCobordism S DecoratedSurface.empty} {X}, H.IsGluing N X →
      τ (glue H N) = τ X := fun hX => hcongr _ _ ((isGluing_glue _ _).isDiffeomorphic hX)
  -- the radical of the empty surface is the kernel of the invariant
  have hE : ∀ N c, pairWith τ N c = τ N * Finsupp.linearCombination k τ c := fun N c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, mul_add]
    | single H a =>
      simp [pairWith, hmul H N _ (isGluing_glue H N)]
      ring
  have hrad : LinearMap.ker (π DecoratedSurface.empty) =
      LinearMap.ker (Finsupp.linearCombination k τ) := by
    rw [h.ker_eq]
    ext c
    rw [mem_radical, LinearMap.mem_ker]
    exact ⟨fun h => by simpa [hE, E, hone] using h E, fun h N => by rw [hE, h, mul_zero]⟩
  let e : obj DecoratedSurface.empty ≃ₗ[k] k :=
    ((π DecoratedSurface.empty).quotKerEquivOfSurjective (h.surjective _)).symm ≪≫ₗ
      Submodule.quotEquivOfEq _ _ hrad ≪≫ₗ
        (Finsupp.linearCombination k τ).quotKerEquivOfSurjective fun z =>
          ⟨Finsupp.single E z, by simp [E, hone]⟩
  have he : ∀ c, e (π DecoratedSurface.empty c) = Finsupp.linearCombination k τ c := fun c => by
    have : ((π DecoratedSurface.empty).quotKerEquivOfSurjective (h.surjective _)).symm
        (π DecoratedSurface.empty c) = Submodule.Quotient.mk c := by
      rw [LinearEquiv.symm_apply_eq]
      simp
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, this, Submodule.quotEquivOfEq_mk]
    exact LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _
  let u : 𝟙_ (ModuleCat k) ≅ obj DecoratedSurface.empty := e.symm.toModuleIso
  have hu : u.hom.hom (1 : k) = π DecoratedSurface.empty (Finsupp.single E 1) :=
    (LinearEquiv.symm_apply_eq e).2 (by rw [he]; simp [hone])
  have hvec : ∀ {S} (H : DecoratedCobordism DecoratedSurface.empty S),
      (u.hom ≫ map H).hom (1 : k) = π S (Finsupp.single H 1) := fun {S} H => by
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, hu, h.map_single E H _ (isGluing_glue E H),
      ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, h.ker_eq, mem_radical]
    intro N
    have hassoc : τ (glue (glue E H) N) = τ (glue E (glue H N)) :=
      (hval ((isGluing_glue E H).assoc (isGluing_glue H N) (isGluing_glue (glue E H) N))).symm
    simp [pairWith, hassoc, hmul E _ _ (isGluing_glue E (glue H N)), hone]
  have hcv : ∀ S, cobordismVector k map u S = π S := fun S =>
    Finsupp.lhom_ext fun H a => by
      rw [cobordismVector, Finsupp.linearCombination_single, hvec, ← map_smul]
      simp
  refine ⟨u, hcv, fun S => ?_, fun S c => ?_, fun {S T} H M X hX => ?_, fun X => ?_⟩
  · rw [hcv]
    exact h.surjective S
  · rw [hcv, ← LinearMap.mem_ker, h.ker_eq, mem_radical]
    refine ⟨fun h N Y hY => ?_, fun h N => h N _ fun H => isGluing_glue H N⟩
    rw [show τ ∘ Y = fun H => τ (glue H N) from funext fun H => (hval (hY H)).symm]
    exact h N
  · rw [hvec, hvec]
    exact h.map_single H M X hX
  · refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change e ((u.hom ≫ map X).hom (1 : k)) = τ X • (1 : k)
    rw [hvec, he]
    simp

/-- **Existence.**  The functions with a universal construction are the invariants of closed
cobordisms that are multiplicative and `1` on the empty cobordism. -/
theorem exists_isUniversalConstruction_iff :
    (∃ (obj : DecoratedSurface C → ModuleCat.{max (max 1 u) v w} k)
      (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
      (u : 𝟙_ (ModuleCat k) ≅ obj DecoratedSurface.empty),
      IsUniversalConstruction k τ obj map u) ↔
    (∀ X X', DecoratedCobordism.IsDiffeomorphic X X' → τ X = τ X') ∧
      (∀ M N X, DecoratedCobordism.IsGluing M N X → τ X = τ N * τ M) ∧
      τ (DecoratedCobordism.ofIsEmpty DecoratedSurface.empty DecoratedSurface.empty 0) = 1 := by
  constructor
  · rintro ⟨obj, map, u, h⟩
    exact ⟨fun X X' => apply_eq_of_isDiffeomorphic h, fun M N X => apply_eq_mul h,
      apply_ofIsEmpty_eq_one h⟩
  · rintro ⟨hcongr, hmul, hone⟩
    obtain ⟨obj, map, π, h⟩ := exists_isRadicalQuotient τ hcongr
    obtain ⟨u, -, hu⟩ := exists_isUniversalConstruction_of_isRadicalQuotient hcongr hmul hone h
    exact ⟨obj, map, u, hu⟩

/-- Example: the anomaly `d ^ n` of the closed cobordisms of weight `n`, the factor by which
`τ(M, T, n)` depends on the weight, has a universal construction. -/
theorem exists_isUniversalConstruction_anomaly {d : k} (hd : d ≠ 0) :
    ∃ (obj : DecoratedSurface C → ModuleCat.{max (max 1 u) v w} k)
      (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
      (u : 𝟙_ (ModuleCat k) ≅ obj DecoratedSurface.empty),
      IsUniversalConstruction k
        (fun X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
          DecoratedSurface.empty => d ^ X.weight) obj map u := by
  refine exists_isUniversalConstruction_iff.2 ⟨fun X X' h => ?_, fun M N X h => ?_, ?_⟩
  · obtain ⟨ψ, -, -, hw⟩ := h
    simp [hw]
  · obtain ⟨-, -, -, -, -, -, β, -, hw⟩ := h
    have : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
        (DecoratedSurface.empty : DecoratedSurface C).surface.carrier ℝ 1) :=
      AlgebraicTopology.subsingleton_singularCohomology_of_isEmpty (R := ℝ) (A := ℝ) 1
    rw [LinearMap.BilinForm.maslovIndex_of_subsingleton, sub_zero] at hw
    rw [hw, zpow_add₀ hd, mul_comm]
  · exact zpow_zero d

end Construction

end ReshetikhinTuraev.UniversalConstructionTest

namespace AdditionalLemmas.UniversalConstructionSanity

open CategoryTheory MonoidalCategory DGGPR ReshetikhinTuraev TensorCat
open groupCohomology.mulAbelianCocycles₃ (toCocycle cyclic)
open scoped Manifold ContDiff

/-- An orientation-preserving diffeomorphism carries the numbers of a closed graph along. -/
theorem exists_isGraphInvariant_of_diffeomorph {k : Type w} [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
    {P Q : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    (ψ : P.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Q.toBordismB.carrier)
    (hψ : P.toBordismB.orientation.Preserves Q.toBordismB.orientation ψ)
    (hfig : P.graph.figure.map ψ = Q.graph.figure) {z : k}
    (h : ∃ T, P.HasClosedGraph T ∧ IsGraphInvariant k θ D T 0 z) :
    ∃ T, Q.HasClosedGraph T ∧ IsGraphInvariant k θ D T 0 z := by
  obtain ⟨T, hT, hm, hD, i, m, L, Tb, φ, Λ, κ, F, hP, hF, hz⟩ := h
  exact ⟨T.mapDiffeomorph ψ hψ, (congrArg (BordismFigure.map ψ) hT).trans hfig, hm, hD, i, m, L, Tb,
    _, Λ, κ, F, hP.comp_diffeomorph ψ hψ, hF, hz⟩

/-- **Example: the Reshetikhin–Turaev invariant.** Let `D` be a square root of the dimension of a
modular category. There is a universal construction on a function `τ` whose value on a connected
closed cobordism `(M, T, n)` is a number given by a surgery presentation of it, if it has one. That
each has one, and that all give the same number `τ(M, T, n)`, are theorems of Lickorish and Wallace
and of Reshetikhin and Turaev, which are not needed here. On the other closed cobordisms `τ` is the
product over the components. -/
theorem exists_isUniversalConstruction_of_isModular {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    {k : Type (max (max 1 u) v w)} [Field k] [IsAlgClosed k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
    (hθ : IsModular k θ) (hD : D ^ 2 = premodularDim k θ) :
    ∃ (τ : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty → k)
      (obj : DecoratedSurface C → ModuleCat.{max (max 1 u) v w} k)
      (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
      (u : 𝟙_ (ModuleCat k) ≅ obj DecoratedSurface.empty),
      IsUniversalConstruction k τ obj map u ∧
        ∀ X, ConnectedSpace X.toBordismB.carrier → ∀ T, X.HasClosedGraph T →
          (∃ z, IsGraphInvariant k θ D T X.weight z) →
            IsGraphInvariant k θ D T X.weight (τ X) := by
  let := BraidedCategory.rigidCategoryOfRightRigidCategory (C := C)
  have ha : D / gaussSum k θ (-1) ≠ 0 := by
    have h1 := hθ.premodularDim_ne_zero (k := k)
    refine div_ne_zero (fun h => h1 (by rw [← hD, h, zero_pow two_ne_zero]))
      (right_ne_zero_of_mul (a := gaussSum k θ 1) ?_)
    rwa [hθ.gaussSum_mul_gaussSum]
  let p : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty → k → Prop :=
    fun P z => ∃ T, P.HasClosedGraph T ∧ IsGraphInvariant k θ D T 0 z
  obtain ⟨τ, h1, h2, h3⟩ := DecoratedCobordism.exists_multiplicative (K := C)
    (fun P => Classical.epsilon (p P)) ha fun P Q ψ hψ hfig =>
      congrArg Classical.epsilon (funext fun z => propext
        ⟨exists_isGraphInvariant_of_diffeomorph ψ hψ hfig,
          exists_isGraphInvariant_of_diffeomorph ψ.symm hψ.diffeomorph_symm (by
            rw [← hfig, BordismFigure.map_map_eq ψ ψ.symm _ (ψ.mdifferentiable (by simp))
              (ψ.symm.mdifferentiable (by simp)),
              show (ψ.symm ∘ ψ : P.toBordismB.carrier → _) = id from funext ψ.symm_apply_apply,
              BordismFigure.map_id_eq])⟩)
  obtain ⟨obj, map, u, hu⟩ := UniversalConstructionTest.exists_isUniversalConstruction_iff.2
    ⟨fun X X' h => by
      have h4 := UniversalConstructionTest.isGluing_ofIsEmpty_right X
      exact (h1 _ _ _ h4).trans
        (h1 _ _ _ (StatementNotions.DGGPR.isGluing_of_isDiffeomorphic h4 h)).symm,
      h1, (h2 _ inferInstance).trans (zpow_zero _)⟩
  refine ⟨τ, obj, map, u, hu, fun X hX T hT ⟨z, hz⟩ => ?_⟩
  obtain ⟨y, hy, -⟩ := SkeinStructure.IsGraphInvariant.iff_weightless.1 hz
  obtain ⟨T', hT', h5⟩ := Classical.epsilon_spec (p := p X) ⟨y, T, hT, hy⟩
  exact SkeinStructure.IsGraphInvariant.iff_weightless.2
    ⟨_, SkeinStructure.IsGraphInvariant.congr_figure h5 (hT.trans hT'.symm), h3 X hX⟩

/-- The semion category over a field with a primitive fourth root of unity `ξ`, the twist of the
semion. -/
abbrev Semion {k : Type 1} [Field k] (ξ : kˣ) (hξ : orderOf ξ = 4) : Type 1 :=
  VecG k (toCocycle (cyclic (n := 2) ξ (orderOf_dvd_iff_pow_eq_one.1 hξ.dvd)
    (orderOf_dvd_iff_pow_eq_one.1 hξ.dvd)))

/-- Example: the Reshetikhin–Turaev invariant of the semion category has a universal construction,
for each square root `D` of `2`. -/
theorem exists_isUniversalConstruction_semion {k : Type 1} [Field k] [IsAlgClosed k] (ξ : kˣ)
    (hξ : orderOf ξ = 4) {D : k} (hD : D ^ 2 = 2) :
    ∃ (τ : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface (Semion ξ hξ))
        DecoratedSurface.empty → k)
      (obj : DecoratedSurface (Semion ξ hξ) → ModuleCat.{1} k)
      (map : ∀ {S T : DecoratedSurface (Semion ξ hξ)}, DecoratedCobordism S T → (obj S ⟶ obj T))
      (u : 𝟙_ (ModuleCat k) ≅ obj DecoratedSurface.empty),
      IsUniversalConstruction k τ obj map u ∧
        ∀ X, ConnectedSpace X.toBordismB.carrier → ∀ T, X.HasClosedGraph T →
          (∃ z, IsGraphInvariant k (VecG.twist _) D T X.weight z) →
            IsGraphInvariant k (VecG.twist _) D T X.weight (τ X) := by
  refine exists_isUniversalConstruction_of_isModular.{0}
    ((VecG.isModular_twist_cyclic_iff ξ _ _).2 ?_) (hD.trans ?_)
  · rw [orderOf_pow_of_dvd two_ne_zero (by rw [hξ]; norm_num), hξ]
  · rw [VecG.premodularDim_twist]
    simp

end AdditionalLemmas.UniversalConstructionSanity

end
