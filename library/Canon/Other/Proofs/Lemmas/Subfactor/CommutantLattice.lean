import Canon.Other.Proofs.Subfactor.StandardInvariant
import Canon.Other.Proofs.Lemmas.Subfactor.ExtremalTower
import Canon.Other.Proofs.Lemmas.Subfactor.TowerRowData
import Canon.Other.Proofs.Lemmas.Subfactor.TowerExistence
import Canon.Other.Proofs.Lemmas.Subfactor.TowerUnion
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Logic.Small.Basic

/-!
# The standard invariant of an extremal subfactor

The higher relative commutants of a Jones tower of an extremal subfactor form a standard λ-lattice,
the standard invariant read off from the tower. Their union is a countable union of finite
dimensional spaces, so it is modelled in the lowest universe.

## Main definitions

* `Canon.Subfactor.JonesTower.CommutantModel`
* `Canon.Subfactor.JonesTower.lattice`

## Main results

* `Canon.Subfactor.JonesTower.isStandardInvariant_lattice`
* `Canon.Subfactor.exists_isStandardInvariant_of_isExtremal`
-/

noncomputable section

open scoped ComplexOrder

namespace Canon.Subfactor

open FiniteVonNeumannAlgebra

universe u

namespace JonesTower

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M}

section

variable (T : N.JonesTower)

/-- The union of the relative commutants `P_0′ ∩ P_n`. -/
def commutantUnion : StarSubalgebra ℂ T.Union where
  carrier := {x | ∃ n, x ∈ T.commutantRegion 0 n}
  mul_mem' := fun ⟨m, hx⟩ ⟨n, hy⟩ => ⟨max m n,
    mul_mem (T.commutantRegion_mono le_rfl (le_max_left m n) hx)
      (T.commutantRegion_mono le_rfl (le_max_right m n) hy)⟩
  one_mem' := ⟨0, one_mem _⟩
  add_mem' := fun ⟨m, hx⟩ ⟨n, hy⟩ => ⟨max m n,
    add_mem (T.commutantRegion_mono le_rfl (le_max_left m n) hx)
      (T.commutantRegion_mono le_rfl (le_max_right m n) hy)⟩
  zero_mem' := ⟨0, zero_mem _⟩
  algebraMap_mem' c := ⟨0, algebraMap_mem _ c⟩
  star_mem' := fun ⟨n, hx⟩ => ⟨n, star_mem hx⟩

/-- The union of the relative commutants is a countable union of finite-dimensional spaces. -/
instance small_commutantUnion : Small.{0} (commutantUnion T) := by
  have key : ∀ n, ∃ (d : ℕ) (g : (Fin d → ℂ) → commutantUnion T),
      ∀ x : commutantUnion T, (x : T.Union) ∈ T.commutantRegion 0 n → ∃ c, g c = x := fun n => by
    have : FiniteDimensional ℂ (T.evenRow n) := T.finiteDimensional_evenRow n
    let e := (Module.finBasis ℂ (T.evenRow n)).equivFun
    let incl : T.evenRow n → commutantUnion T := fun X =>
      ⟨T.toUnion n (X : T.obj n), n, (T.toUnion_mem_commutantRegion_iff (Nat.zero_le n)).2 X.2⟩
    refine ⟨_, fun c => incl (e.symm c), fun x hx => ?_⟩
    obtain ⟨X, hX, hXx⟩ := (T.mem_commutantRegion (Nat.zero_le n)).1 hx
    exact ⟨e ⟨X, hX⟩, (congrArg incl (e.symm_apply_apply ⟨X, hX⟩)).trans (Subtype.ext hXx)⟩
  choose d g hg using key
  refine small_of_surjective (α := Σ n, Fin (d n) → ℂ) (f := fun p => g p.1 p.2) fun x => ?_
  obtain ⟨n, hn⟩ := x.2
  obtain ⟨c, hc⟩ := hg n x hn
  exact ⟨⟨n, c⟩, hc⟩

/-- The union of the relative commutants, moved to the lowest universe. -/
def CommutantModel : Type := Shrink.{0} (commutantUnion T)

instance : Ring (CommutantModel T) := inferInstanceAs (Ring (Shrink.{0} (commutantUnion T)))

instance : Algebra ℂ (CommutantModel T) :=
  inferInstanceAs (Algebra ℂ (Shrink.{0} (commutantUnion T)))

/-- The identification of the model with the union. -/
def modelEquiv : CommutantModel T ≃ₐ[ℂ] commutantUnion T :=
  Shrink.algEquiv ℂ (commutantUnion T)

instance : StarRing (CommutantModel T) where
  star x := (modelEquiv T).symm (star (modelEquiv T x))
  star_involutive x := by simp
  star_mul x y := by
    apply (modelEquiv T).injective
    simp
  star_add x y := by
    apply (modelEquiv T).injective
    simp

instance : StarModule ℂ (CommutantModel T) where
  star_smul c x := by
    apply (modelEquiv T).injective
    show modelEquiv T ((modelEquiv T).symm _) = modelEquiv T (star c • (modelEquiv T).symm _)
    simp

/-- The model inside the union of the tower. -/
def modelHom : CommutantModel T →⋆ₐ[ℂ] T.Union where
  toAlgHom := (commutantUnion T).toSubalgebra.val.comp (modelEquiv T).toAlgHom
  map_star' x := by
    show ((modelEquiv T ((modelEquiv T).symm _) : commutantUnion T) : T.Union) = _
    simp
    rfl

/-- The model maps injectively into the union of the tower. -/
theorem modelHom_injective : Function.Injective (modelHom T) :=
  fun _ _ h => (modelEquiv T).injective (Subtype.ext h)

/-- Every element of a higher relative commutant comes from the model. -/
theorem exists_modelHom_eq {i j : ℕ} {x : T.Union} (hx : x ∈ T.commutantRegion i j) :
    ∃ y, modelHom T y = x :=
  ⟨(modelEquiv T).symm ⟨x, j, T.commutantRegion_mono (Nat.zero_le i) le_rfl hx⟩, by
    show ((modelEquiv T ((modelEquiv T).symm _) : commutantUnion T) : T.Union) = x
    rw [AlgEquiv.apply_symm_apply]⟩

end

/-- `P_i′ ∩ P_j` inside the model of the union of the relative commutants. -/
def commutantAlg (T : N.JonesTower) (i j : ℕ) : StarSubalgebra ℂ (CommutantModel T) :=
  (T.commutantRegion i j).comap (modelHom T)

/-- An element of a higher relative commutant, in the model. -/
def ofRegion (T : N.JonesTower) {i j : ℕ} {x : T.Union} (hx : x ∈ T.commutantRegion i j) :
    CommutantModel T :=
  (exists_modelHom_eq T hx).choose

theorem modelHom_ofRegion (T : N.JonesTower) {i j : ℕ} {x : T.Union}
    (hx : x ∈ T.commutantRegion i j) : modelHom T (ofRegion T hx) = x :=
  (exists_modelHom_eq T hx).choose_spec

/-- The Jones projection `e_{n+1}` in the model. -/
def projModel (T : N.JonesTower) (n : ℕ) : CommutantModel T :=
  ofRegion T ((T.toUnion_mem_commutantRegion_iff (Nat.le_add_right n 2)).2
    (T.proj_mem_higherRelativeCommutant le_rfl))

theorem modelHom_projModel (T : N.JonesTower) (n : ℕ) :
    modelHom T (projModel T n) = T.toUnion (n + 2) (T.proj n) :=
  modelHom_ofRegion T _

/-- A higher relative commutant, carried into the model. -/
def commutantHom (T : N.JonesTower) {i j : ℕ} (h : i ≤ j) :
    T.higherRelativeCommutant h →⋆ₐ[ℂ] commutantAlg T i j :=
  have key : ∀ X : T.higherRelativeCommutant h,
      T.toUnion j (X : T.obj j) ∈ T.commutantRegion i j :=
    fun X => (T.toUnion_mem_commutantRegion_iff h).2 X.2
  { toFun := fun X => ⟨ofRegion T (key X), by
      show modelHom T (ofRegion T (key X)) ∈ T.commutantRegion i j
      rw [modelHom_ofRegion]
      exact key X⟩
    map_one' := Subtype.ext (modelHom_injective T (by simp [modelHom_ofRegion]))
    map_mul' := fun X Y => Subtype.ext (modelHom_injective T (by simp [modelHom_ofRegion]))
    map_zero' := Subtype.ext (modelHom_injective T (by simp [modelHom_ofRegion]))
    map_add' := fun X Y => Subtype.ext (modelHom_injective T (by simp [modelHom_ofRegion]))
    commutes' := fun c => Subtype.ext (modelHom_injective T (by
      simp [modelHom_ofRegion, AlgHomClass.commutes]))
    map_star' := fun X => Subtype.ext (modelHom_injective T (by
      simp [modelHom_ofRegion, map_star])) }

theorem modelHom_commutantHom (T : N.JonesTower) {i j : ℕ} (h : i ≤ j)
    (X : T.higherRelativeCommutant h) :
    modelHom T (commutantHom T h X).1 = T.toUnion j (X : T.obj j) :=
  modelHom_ofRegion T ((T.toUnion_mem_commutantRegion_iff h).2 X.2)

theorem commutantHom_bijective (T : N.JonesTower) {i j : ℕ} (h : i ≤ j) :
    Function.Bijective (commutantHom T h) := by
  refine ⟨fun X Y hXY => Subtype.ext (T.toUnion_injective j ?_), fun x => ?_⟩
  · rw [← modelHom_commutantHom T h X, ← modelHom_commutantHom T h Y, hXY]
  · have hx : modelHom T x.1 ∈ T.commutantRegion i j := x.2
    obtain ⟨X, hX, hXx⟩ := (T.mem_commutantRegion h).1 hx
    exact ⟨⟨X, hX⟩, Subtype.ext (modelHom_injective T
      ((modelHom_commutantHom T h ⟨X, hX⟩).trans hXx))⟩

theorem finrank_commutantAlg (T : N.JonesTower) {i j : ℕ} (h : i ≤ j) :
    Module.finrank ℂ (commutantAlg T i j) = Module.finrank ℂ (T.higherRelativeCommutant h) :=
  (LinearEquiv.finrank_eq
    (LinearEquiv.ofBijective (commutantHom T h).toAlgHom.toLinearMap
      (commutantHom_bijective T h))).symm

/-- An expectation onto `P_i′ ∩ P_j` is the element with the same traces against it. -/
theorem eq_toUnion_of_expectation (T : N.JonesTower) {i j : ℕ} (h : i ≤ j) {x : T.Union}
    {y : CommutantModel T} (hy : y ∈ commutantAlg T i j)
    (hyx : ∀ z ∈ commutantAlg T i j,
      T.unionTr (modelHom T z * modelHom T y) = T.unionTr (modelHom T z * x)) {Z : T.obj j}
    (hZ : Z ∈ T.higherRelativeCommutant h)
    (hZx : ∀ a ∈ T.higherRelativeCommutant h, tr (a * Z) = T.unionTr (T.toUnion j a * x)) :
    modelHom T y = T.toUnion j Z := by
  refine T.eq_of_unionTr_mul_eq (S := T.commutantRegion i j) hy
    ((T.toUnion_mem_commutantRegion_iff h).2 hZ) fun z hz => ?_
  obtain ⟨a, ha, rfl⟩ := (T.mem_commutantRegion h).1 hz
  rw [← map_mul, T.unionTr_toUnion, hZx a ha]
  have h1 := hyx (ofRegion T hz) (show modelHom T (ofRegion T hz) ∈ _ by
    rw [modelHom_ofRegion]; exact hz)
  rwa [modelHom_ofRegion] at h1

/-- The expectation onto `P_i′ ∩ P_n` of an element of `P_i′ ∩ P_(n+1)`. -/
theorem expectation_right (T : N.JonesTower) {i n : ℕ} (h : i ≤ n) {x y : CommutantModel T}
    (hx : x ∈ commutantAlg T i (n + 1)) (hy : y ∈ commutantAlg T i n)
    (hyx : ∀ z ∈ commutantAlg T i n,
      T.unionTr (modelHom T z * modelHom T y) = T.unionTr (modelHom T z * modelHom T x)) :
    ∃ X Z, Z ∈ T.higherRelativeCommutant h ∧ modelHom T x = T.toUnion (n + 1) X ∧
      modelHom T y = T.toUnion n Z ∧
      (∀ W, T.unionTr (T.toUnion n W * modelHom T y) = T.unionTr (T.toUnion n W * modelHom T x)) ∧
      T.proj n * T.incl (n + 1) X * T.proj n = T.incl (n + 1) (T.incl n Z) * T.proj n := by
  obtain ⟨X, hX, hXx⟩ := (T.mem_commutantRegion (h.trans n.le_succ)).1 hx
  change T.toUnion (n + 1) X = (modelHom T x) at hXx
  obtain ⟨Z, hZ, -, htr, he⟩ := T.exists_expectation h hX
  have hexp : ∀ a, tr (a * Z) = T.unionTr (T.toUnion n a * (modelHom T x)) := fun a => by
    rw [htr, ← T.toUnion_incl n a, ← hXx, ← map_mul, T.unionTr_toUnion]
  have hyZ := eq_toUnion_of_expectation T h hy hyx hZ fun a _ => hexp a
  exact ⟨X, Z, hZ, hXx.symm, hyZ, fun W => by
    rw [hyZ, ← map_mul, T.unionTr_toUnion, hexp], he⟩

theorem finrank_commutantAlg_bot (T : N.JonesTower) {i j : ℕ} (h : j ≤ i) :
    commutantAlg T i j = ⊥ := by
  refine le_bot_iff.1 fun x hx => ?_
  obtain ⟨c, hc⟩ := StarSubalgebra.mem_bot.1 ((T.commutantRegion_eq_bot h).le hx)
  exact StarSubalgebra.mem_bot.2 ⟨c, modelHom_injective T (by rw [AlgHomClass.commutes, hc]; rfl)⟩

variable (T : N.JonesTower)

theorem finrank_commutantAlg_eq (i k : ℕ) :
    Module.finrank ℂ (commutantAlg T i (i + k)) = Module.finrank ℂ (T.evenRow k) :=
  (finrank_commutantAlg T (Nat.le_add_right i k)).trans
    (T.finrank_higherRelativeCommutant
      (N.exists_isPimsnerPopaBasis T.hasFiniteIndex).choose_spec i k).2

theorem finiteDimensional_commutantAlg (i j : ℕ) :
    FiniteDimensional ℂ (commutantAlg T i j) := by
  have key : ∀ k, FiniteDimensional ℂ (commutantAlg T i (i + k)) := fun k => by
    have := (T.finrank_higherRelativeCommutant
      (N.exists_isPimsnerPopaBasis T.hasFiniteIndex).choose_spec i k).1
    exact Module.Finite.of_surjective
      (commutantHom T (Nat.le_add_right i k)).toAlgHom.toLinearMap
      (commutantHom_bijective T (Nat.le_add_right i k)).2
  have hle : commutantAlg T i j ≤ commutantAlg T i (i + (j - i)) := fun x hx =>
    T.commutantRegion_mono le_rfl (by omega) hx
  have : FiniteDimensional ℂ
      (commutantAlg T i (i + (j - i))).toSubalgebra.toSubmodule := key (j - i)
  exact Submodule.finiteDimensional_of_le
    (S₁ := (commutantAlg T i j).toSubalgebra.toSubmodule)
    (S₂ := (commutantAlg T i (i + (j - i))).toSubalgebra.toSubmodule) fun x hx => hle hx

theorem finrank_commutantAlg_mul {i n : ℕ} (h : i ≤ n) :
    Module.finrank ℂ ((commutantAlg T i (n + 2)).toSubalgebra.toSubmodule.map
      (LinearMap.mulRight ℂ (projModel T n))) =
      Module.finrank ℂ (commutantAlg T i (n + 1)) := by
  refine Eq.trans ?_ ((T.finrank_map_mulRight_proj h).trans
    (finrank_commutantAlg T (h.trans n.le_succ)).symm)
  have h2 := h.trans (Nat.le_add_right n 2)
  set S := (T.higherRelativeCommutant h2).toSubalgebra.toSubmodule.map
    (LinearMap.mulRight ℂ (T.proj n))
  let v : T.Union →ₗ[ℂ] T.Union := LinearMap.mulRight ℂ (T.toUnion (n + 2) (T.proj n))
  have himg : ∀ w, w ∈ S.map (T.toUnion (n + 2)).toAlgHom.toLinearMap ↔
      ∃ z ∈ T.commutantRegion i (n + 2), v z = w := by
    intro w
    constructor
    · rintro ⟨_, ⟨Z, hZ, rfl⟩, rfl⟩
      exact ⟨_, (T.toUnion_mem_commutantRegion_iff h2).2 hZ,
        (map_mul (T.toUnion (n + 2)) Z (T.proj n)).symm⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨Z, hZ, rfl⟩ := (T.mem_commutantRegion h2).1 hz
      exact ⟨_, ⟨Z, hZ, rfl⟩, map_mul (T.toUnion (n + 2)) Z (T.proj n)⟩
  refine ((Submodule.equivMapOfInjective
    (modelHom T).toAlgHom.toLinearMap (modelHom_injective T) _).finrank_eq).trans ?_
  refine Eq.trans ?_ ((Submodule.equivMapOfInjective (T.toUnion (n + 2)).toAlgHom.toLinearMap
    (T.toUnion_injective (n + 2)) S).finrank_eq).symm
  refine congrArg (fun W : Submodule ℂ T.Union => Module.finrank ℂ W)
    (Submodule.ext fun w => ?_)
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine (himg _).2 ⟨modelHom T z, hz, ?_⟩
    show modelHom T z * _ = modelHom T (z * projModel T n)
    rw [map_mul, modelHom_projModel]
  · intro hw
    obtain ⟨z, hz, rfl⟩ := (himg _).1 hw
    refine ⟨_, ⟨ofRegion T hz, ?_, rfl⟩, ?_⟩
    · show modelHom T (ofRegion T hz) ∈ T.commutantRegion i (n + 2)
      rw [modelHom_ofRegion]; exact hz
    · show modelHom T (ofRegion T hz * projModel T n) = _
      rw [map_mul, modelHom_projModel, modelHom_ofRegion]
      rfl

theorem finrank_commutantAlg_shift (i j : ℕ) :
    Module.finrank ℂ (commutantAlg T (i + 1) (j + 1)) =
      Module.finrank ℂ (commutantAlg T i j) := by
  by_cases h : i ≤ j
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show i + k + 1 = i + 1 + k by omega, finrank_commutantAlg_eq T,
      finrank_commutantAlg_eq T]
  · have hbot : ∀ a b, b ≤ a →
        Module.finrank ℂ (commutantAlg T a b) = Module.finrank ℂ (T.evenRow 0) := fun a b hab =>
      (congrArg (fun S : StarSubalgebra ℂ (CommutantModel T) => Module.finrank ℂ S)
        ((finrank_commutantAlg_bot T hab).trans
          (finrank_commutantAlg_bot T (Nat.add_zero a).le).symm)).trans
        (finrank_commutantAlg_eq T a 0)
    exact (hbot _ _ (by omega)).trans (hbot _ _ (by omega)).symm

/-- An expectation in the model, read in the union of the tower. -/
theorem unionTr_of_expectation {S : StarSubalgebra ℂ (CommutantModel T)} {x y : CommutantModel T}
    (h : ∀ z ∈ S, (T.unionTr.comp (modelHom T).toAlgHom.toLinearMap) (z * y) =
      (T.unionTr.comp (modelHom T).toAlgHom.toLinearMap) (z * x)) :
    ∀ z ∈ S, T.unionTr (modelHom T z * modelHom T y) = T.unionTr (modelHom T z * modelHom T x) :=
  fun z hz => by rw [← map_mul, ← map_mul]; exact h z hz

variable (hN : N.IsExtremal)

include hN

/-- The standard λ-lattice of the higher relative commutants of an extremal subfactor. -/
def lattice : StandardLambdaLattice where
  Alg := CommutantModel T
  alg := commutantAlg T
  tr := T.unionTr.comp (modelHom T).toAlgHom.toLinearMap
  proj := projModel T
  lam := N.index.toReal⁻¹
  lam_pos := T.inv_index_pos
  tr_one := by
    show T.unionTr (modelHom T 1) = 1
    rw [map_one, T.unionTr_one]
  tr_mul_comm x y := by
    show T.unionTr (modelHom T (x * y)) = T.unionTr (modelHom T (y * x))
    rw [map_mul (modelHom T), map_mul (modelHom T), T.unionTr_mul_comm]
  tr_star_mul_self_pos x hx := by
    show 0 < T.unionTr (modelHom T (star x * x))
    rw [map_mul (modelHom T), map_star]
    exact T.unionTr_star_mul_self_pos _ fun h =>
      hx (modelHom_injective T (h.trans (map_zero _).symm))
  alg_eq_bot i j h := finrank_commutantAlg_bot T h
  alg_mono i j k l h h' _ hx := T.commutantRegion_mono h h' hx
  finiteDimensional := finiteDimensional_commutantAlg T
  exhaustive x := (modelEquiv T x).2
  commutingSquare i j h x hx y hy := by
    obtain ⟨X, Z, -, -, -, hexp, -⟩ :=
      expectation_right T (show i + 1 ≤ j from h) hx hy.1 (unionTr_of_expectation T hy.2)
    refine ⟨T.commutantRegion_mono (Nat.le_succ i) le_rfl hy.1, fun z hz => ?_⟩
    show T.unionTr (modelHom T (z * y)) = T.unionTr (modelHom T (z * x))
    rw [map_mul (modelHom T), map_mul (modelHom T)]
    have hz' : (modelHom T z) ∈ T.commutantRegion i j := hz
    obtain ⟨a, -, ha⟩ := (T.mem_commutantRegion h.le).1 hz'
    show T.unionTr (modelHom T z * modelHom T y) = T.unionTr (modelHom T z * modelHom T x)
    rw [← ha]
    exact hexp a
  proj_mem n := by
    show modelHom T (projModel T n) ∈ T.commutantRegion n (n + 2)
    rw [modelHom_projModel]
    exact (T.toUnion_mem_commutantRegion_iff (Nat.le_add_right n 2)).2
      (T.proj_mem_higherRelativeCommutant le_rfl)
  isStarProjection_proj n := by
    refine ⟨modelHom_injective T ?_, modelHom_injective T ?_⟩
    · rw [map_mul, modelHom_projModel, ← map_mul, (T.isBasicConstruction n).proj_mul_self]
    · rw [map_star, modelHom_projModel, ← map_star, (T.isBasicConstruction n).proj_star]
  proj_commute m n h := modelHom_injective T (by
    rw [map_mul, map_mul, modelHom_projModel, modelHom_projModel]
    exact (T.commute_commutantRegion (i := m) (j := m + 2) (k := n)
    (l := n + 2) h ((T.toUnion_mem_commutantRegion_iff (Nat.le_add_right m 2)).2
      (T.proj_mem_higherRelativeCommutant le_rfl))
    ((T.toUnion_mem_commutantRegion_iff (Nat.le_add_right n 2)).2
      (T.proj_mem_higherRelativeCommutant le_rfl))).eq)
  proj_mul_proj_succ_mul_proj n := by
    refine modelHom_injective T ?_
    simp only [map_mul, map_smul, modelHom_projModel]
    show T.toUnion (n + 2) (T.proj n) * T.toUnion (n + 3) (T.proj (n + 1)) *
      T.toUnion (n + 2) (T.proj n) = ((N.index.toReal⁻¹ : ℝ) : ℂ) • T.toUnion (n + 2) (T.proj n)
    rw [← T.toUnion_incl (n + 2) (T.proj n), ← map_mul, ← map_mul,
      T.proj_mul_proj_succ_mul_proj n, map_smul]
  proj_succ_mul_proj_mul_proj_succ n := by
    refine modelHom_injective T ?_
    simp only [map_mul, map_smul, modelHom_projModel]
    show T.toUnion (n + 3) (T.proj (n + 1)) * T.toUnion (n + 2) (T.proj n) *
      T.toUnion (n + 3) (T.proj (n + 1)) =
        ((N.index.toReal⁻¹ : ℝ) : ℂ) • T.toUnion (n + 3) (T.proj (n + 1))
    rw [← T.toUnion_incl (n + 2) (T.proj n), ← map_mul, ← map_mul,
      T.proj_succ_mul_proj_mul_proj_succ n, map_smul]
  proj_mul_mul_proj_right i n h x hx y hy := by
    obtain ⟨X, Z, -, hXx, hyZ, -, he⟩ :=
      expectation_right T h hx hy.1 (unionTr_of_expectation T hy.2)
    refine modelHom_injective T ?_
    simp only [map_mul, modelHom_projModel]
    show T.toUnion (n + 2) (T.proj n) * (modelHom T x) * T.toUnion (n + 2) (T.proj n) =
      (modelHom T y) * T.toUnion (n + 2) (T.proj n)
    rw [hyZ, hXx, ← T.toUnion_incl n Z, ← T.toUnion_incl (n + 1) X,
      ← T.toUnion_incl (n + 1) (T.incl n Z), ← map_mul, ← map_mul, ← map_mul, he]
  proj_mul_mul_proj_left n j h x hx y hy := by
    obtain ⟨X, hX, hXx⟩ := (T.mem_commutantRegion h.le).1 hx
    obtain ⟨W, hW, he, htr⟩ := T.exists_average hN (show n + 2 ≤ j from h) hX
    change T.toUnion j X = (modelHom T x) at hXx
    have hyW : modelHom T y = T.toUnion j W :=
      eq_toUnion_of_expectation T (show n + 2 ≤ j from h) hy.1
        (unionTr_of_expectation T hy.2) hW fun Z hZ => by
        rw [htr Z hZ, ← hXx, ← map_mul, T.unionTr_toUnion]
    refine modelHom_injective T ?_
    simp only [map_mul, modelHom_projModel]
    show T.toUnion (n + 2) (T.proj n) * (modelHom T x) * T.toUnion (n + 2) (T.proj n) =
      (modelHom T y) * T.toUnion (n + 2) (T.proj n)
    rw [hyW, ← hXx, ← T.toUnion_inclLE (show n + 2 ≤ j from h) (T.proj n), ← map_mul, ← map_mul,
      ← map_mul, he]
  tr_mul_proj_right n z hz := by
    obtain ⟨Z, -, hZz⟩ := (T.mem_commutantRegion (Nat.zero_le (n + 1))).1 hz
    show T.unionTr (modelHom T (z * projModel T n)) = _ * T.unionTr (modelHom T z)
    rw [map_mul, modelHom_projModel]
    show T.unionTr ((modelHom T z) * T.toUnion (n + 2) (T.proj n)) =
      ((N.index.toReal⁻¹ : ℝ) : ℂ) * T.unionTr (modelHom T z)
    change _ = (modelHom T z) at hZz
    rw [← hZz, ← T.toUnion_incl (n + 1) Z, ← map_mul, T.unionTr_toUnion, T.unionTr_toUnion,
      T.tr_incl_mul_proj n, T.tr_incl]
  tr_mul_proj_left n k z hz := by
    have hz' := T.commutantRegion_mono le_rfl (le_max_left k (n + 2)) hz
    obtain ⟨Z, hZ, hZz⟩ :=
      (T.mem_commutantRegion (le_trans (by omega) (le_max_right k (n + 2)))).1 hz'
    show T.unionTr (modelHom T (z * projModel T n)) = _ * T.unionTr (modelHom T z)
    rw [map_mul, modelHom_projModel]
    show T.unionTr ((modelHom T z) * T.toUnion (n + 2) (T.proj n)) =
      ((N.index.toReal⁻¹ : ℝ) : ℂ) * T.unionTr (modelHom T z)
    change _ = (modelHom T z) at hZz
    rw [← hZz, ← T.toUnion_inclLE (le_max_right k (n + 2)) (T.proj n), ← map_mul,
      T.unionTr_toUnion, T.unionTr_toUnion, tr_mul_comm]
    have h1 := T.tr_mul_proj_mul_of_isExtremal hN (le_max_right k (n + 2)) (1 : T.obj n) hZ
    rwa [map_one, map_one, one_mul, tr_one, one_mul] at h1
  finrank_shift := finrank_commutantAlg_shift T
  finrank_mul_proj i n h := finrank_commutantAlg_mul T h
  commute i j k l h x hx y hy := modelHom_injective T (by
    rw [map_mul, map_mul]; exact (T.commute_commutantRegion h hx hy).eq)

/-- The lattice is read off from the tower. -/
theorem isStandardInvariant_lattice : T.IsStandardInvariant (T.lattice hN) := by
  let φ := fun j => commutantHom T (Nat.zero_le j)
  have hφ := fun j => commutantHom_bijective T (Nat.zero_le j)
  let θ := fun j => (StarAlgEquiv.ofBijective (φ j) (hφ j)).symm
  let g : ∀ j, commutantAlg T 0 j →⋆ₐ[ℂ] T.obj j := fun j =>
    (T.higherRelativeCommutant (Nat.zero_le j)).subtype.comp (θ j : _ →⋆ₐ[ℂ] _)
  have hg : ∀ j x, T.toUnion j (g j x) = (modelHom T x) := fun j x =>
    (modelHom_commutantHom T (Nat.zero_le j) _).symm.trans
      (congrArg (fun z : commutantAlg T 0 j => modelHom T z.1)
        ((StarAlgEquiv.ofBijective (φ j) (hφ j)).apply_symm_apply x))
  refine ⟨?_, g, fun j x => ?_, fun i j h => ?_, fun n => ?_, fun j x => ?_⟩
  · show _ = ENNReal.ofReal N.index.toReal⁻¹⁻¹
    rw [inv_inv, ENNReal.ofReal_toReal T.hasFiniteIndex]
  · refine T.toUnion_injective (j + 1) ?_
    exact (hg (j + 1) _).trans (((T.toUnion_incl j (g j x)).trans (hg j x)).symm)
  · refine Set.Subset.antisymm ?_ fun X hX => ?_
    · rintro _ ⟨x, hx, rfl⟩
      refine (T.toUnion_mem_commutantRegion_iff h).1 ?_
      exact (hg j x).symm ▸ hx
    · have hz := (T.toUnion_mem_commutantRegion_iff h).2 hX
      refine ⟨⟨ofRegion T hz, ?_⟩, ?_,
        T.toUnion_injective j ((hg _ _).trans (modelHom_ofRegion T hz))⟩
      · show modelHom T (ofRegion T hz) ∈ T.commutantRegion 0 j
        rw [modelHom_ofRegion]
        exact T.commutantRegion_mono (Nat.zero_le i) le_rfl hz
      · show modelHom T (ofRegion T hz) ∈ T.commutantRegion i j
        rw [modelHom_ofRegion]
        exact hz
  · exact T.toUnion_injective (n + 2) ((hg _ _).trans (modelHom_projModel T n))
  · exact congrArg T.unionTr (hg j x)

end JonesTower

/-- An extremal subfactor of finite index has a standard invariant. -/
theorem exists_isStandardInvariant_of_isExtremal {M : Type u} [CStarAlgebra M]
    [FiniteVonNeumannAlgebra M] [IIOneFactor M] {N : Subfactor M} (hfin : N.HasFiniteIndex)
    (hN : N.IsExtremal) : ∃ L, N.IsStandardInvariant L := by
  obtain ⟨T⟩ := N.nonempty_jonesTower hfin
  exact ⟨T.lattice hN, T, T.isStandardInvariant_lattice hN⟩

end Canon.Subfactor

end
