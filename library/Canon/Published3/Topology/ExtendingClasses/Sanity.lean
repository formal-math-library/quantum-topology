import Canon.Lemmas.Links3.Topology.TorusClass
import Canon.Published3.Topology.ExtendingClasses

/-!
# Tests for the classes that extend over a larger space

* For the torus `S¹ × S¹` in the solid torus `D² × S¹` the classes that extend are the multiples of
  the class of the second projection: a subgroup of rank one in a group of rank two, half of it
  (`extendingClasses_solidTorus`).  They are the classes with the value zero on the boundary of the
  meridian disc (`mem_solidTorus_iff`).
* For a simply connected space, such as a ball that contains the torus, only the class zero extends
  (`extendingClasses_eq_bot`).
* Over a space that retracts to `T` the class of every map extends (`mem_of_retraction`).
* The classes that extend are pull-backs of classes of `X` (`exists_class_of_mem`), and homotopic
  maps `T → X` have the same classes (`mem_of_homotopic`).
-/

namespace Published3.ExtendingClassesSanity

/-- The class `m [z] + n [w]` of the torus extends over the solid torus if and only if `m = 0`. -/
theorem torusMapClass_mem_solidTorus_iff (m n : ℤ) :
    torusMapClass m n ∈ extendingClasses solidTorusBoundary (1, 1) ↔ m = 0 := by
  constructor
  · rintro ⟨f, hf⟩
    have h := DFunLike.congr_fun hf (FundamentalGroup.Concat.mk firstLoop)
    rw [class_solidTorus_firstLoop, torusMapClass_firstLoop] at h
    exact (Multiplicative.ofAdd.injective h).symm
  · rintro rfl
    have h : Circle.inducedClassOfMap ContinuousMap.snd (1, 1) ∈
        extendingClasses solidTorusBoundary (1, 1) := ⟨ContinuousMap.snd, rfl⟩
    simpa [torusMapClass] using Subgroup.zpow_mem _ h n

/-- **Half of the classes extend.** For the solid torus the classes that extend are the multiples of
one class, that of the second projection. -/
theorem extendingClasses_solidTorus : extendingClasses solidTorusBoundary (1, 1) =
    Subgroup.zpowers (Circle.inducedClassOfMap ContinuousMap.snd (1, 1)) := by
  ext φ
  obtain ⟨m, n, rfl⟩ := exists_eq_torusMapClass φ
  rw [torusMapClass_mem_solidTorus_iff, Subgroup.mem_zpowers_iff]
  constructor
  · rintro rfl
    exact ⟨n, by simp [torusMapClass]⟩
  · rintro ⟨k, hk⟩
    have h := DFunLike.congr_fun hk (FundamentalGroup.Concat.mk firstLoop)
    rw [torusMapClass_firstLoop, MonoidHom.zpow_apply, class_snd_firstLoop] at h
    simpa using (congrArg Multiplicative.toAdd h).symm

/-- A class of the torus extends over the solid torus if and only if it has the value zero on the
boundary of the meridian disc. -/
theorem mem_solidTorus_iff (φ : FundamentalGroup.Concat (Circle × Circle) (1, 1) →*
      Multiplicative ℤ) : φ ∈ extendingClasses solidTorusBoundary (1, 1) ↔
    φ (FundamentalGroup.Concat.mk firstLoop) = 1 := by
  obtain ⟨m, n, rfl⟩ := exists_eq_torusMapClass φ
  rw [torusMapClass_mem_solidTorus_iff, torusMapClass_firstLoop]
  exact ofAdd_eq_one.symm

/-- Over a simply connected space only the class zero extends. -/
theorem extendingClasses_eq_bot {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
    [SimplyConnectedSpace X] (i : C(T, X)) (t : T) : extendingClasses i t = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 ?_
  rintro _ ⟨f, rfl⟩
  refine MonoidHom.ext fun γ => ?_
  obtain ⟨γ, rfl⟩ : ∃ δ : Path t t, FundamentalGroup.Concat.mk δ = γ := by
    obtain ⟨δ, hδ⟩ := Quotient.exists_rep (FundamentalGroup.toPath γ.unop)
    exact ⟨δ, MulOpposite.unop_injective hδ⟩
  rw [inducedClassOfMap_comp, inducedClassOfMap_eq_one]
  rfl

/-- Over a space that retracts to `T` the class of every map to the circle extends. -/
theorem mem_of_retraction {T X : Type*} [TopologicalSpace T] [TopologicalSpace X] (i : C(T, X))
    (r : C(X, T)) (hr : r.comp i = ContinuousMap.id T) (t : T) (f : C(T, Circle)) :
    Circle.inducedClassOfMap f t ∈ extendingClasses i t :=
  ⟨f.comp r, by rw [ContinuousMap.comp_assoc, hr, ContinuousMap.comp_id]⟩

/-- A class that extends is the pull-back of a class of the larger space. -/
theorem exists_class_of_mem {T X : Type*} [TopologicalSpace T] [TopologicalSpace X] (i : C(T, X))
    (t : T) {φ : FundamentalGroup.Concat T t →* Multiplicative ℤ} (hφ : φ ∈ extendingClasses i t) :
    ∃ ψ : FundamentalGroup.Concat X (i t) →* Multiplicative ℤ, ∀ γ : Path t t,
      φ (FundamentalGroup.Concat.mk γ) = ψ (FundamentalGroup.Concat.mk (γ.map i.continuous)) := by
  obtain ⟨f, rfl⟩ := hφ
  exact ⟨Circle.inducedClassOfMap f (i t), inducedClassOfMap_comp f i⟩

/-- Homotopic maps `T → X` have the same classes that extend. -/
theorem mem_of_homotopic {T X : Type*} [TopologicalSpace T] [TopologicalSpace X] {i j : C(T, X)}
    (h : i.Homotopic j) (t : T) {φ : FundamentalGroup.Concat T t →* Multiplicative ℤ}
    (hφ : φ ∈ extendingClasses i t) : φ ∈ extendingClasses j t := by
  obtain ⟨f, rfl⟩ := hφ
  refine ⟨f, MonoidHom.ext fun γ => ?_⟩
  rw [inducedClassOfMap_apply, inducedClassOfMap_apply]
  exact (Circle.fundamentalGroupEquiv_map_eq_of_homotopic
    (ContinuousMap.Homotopic.comp (.refl f) h) t γ.unop).symm

end Published3.ExtendingClassesSanity
