import Canon.Other.Proofs.Lemmas.StableHomotopy.CofibreExact
import Canon.Other.Proofs.Lemmas.StableHomotopy.SuspensionHomotopy
import Canon.Other.Proofs.Lemmas.StableHomotopy.TwistEquiv
import Canon.Other.Proofs.Lemmas.Topology.BasedMappingCone

/-!
# The exact sequence of a mapping cone of based spaces

The suspension spectrum of the reduced mapping cone of a based map is, level by level, the mapping
cone of the map of suspension spectra. So stable homotopy turns a based map, the inclusion of its
target in the cone and a boundary lowering the degree by one into an exact sequence.

## Main results

* `Canon.StableHomotopy.stableEquivalences_coneComparison`: the comparison of the two cones.
* `Canon.StableHomotopy.exact_suspensionMap_coneInclusion`: exactness at the target.
* `Canon.StableHomotopy.exact_coneInclusion_boundary`: exactness at the cone.
* `Canon.StableHomotopy.exact_coneBoundary_suspensionMap`: exactness at the source.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Spectrum

variable {A X : TopCat.{0}} {a₀ : A} {x₀ : X} (f : C(A, X)) (hf : f a₀ = x₀)

/-- The reduced mapping cone of a based map, as a space. -/
abbrev coneSpace (f : C(A, X)) (a₀ : A) (x₀ : X) : TopCat.{0} :=
  TopCat.of (MappingCone f a₀ x₀)

/-- The base point of a reduced mapping cone. -/
abbrev coneBase (f : C(A, X)) (a₀ : A) (x₀ : X) : coneSpace f a₀ x₀ :=
  MappingCone.ofTarget f a₀ x₀ x₀

/-- The inclusion of the target in the cone, on suspension spectra. -/
abbrev coneInclusion (f : C(A, X)) (a₀ : A) (x₀ : X) :
    suspensionSpectrum X x₀ ⟶ suspensionSpectrum (coneSpace f a₀ x₀) (coneBase f a₀ x₀) :=
  suspensionMap (MappingCone.ofTarget f a₀ x₀) rfl

/-- The lines of the cone, suspended. -/
def coneLineMap (n : ℕ) : C(SuspensionSpace A a₀ n × I,
    SuspensionSpace (coneSpace f a₀ x₀) (coneBase f a₀ x₀) n) :=
  ⟨fun p => Quot.lift
      (fun a => (Quot.mk _ (a.1, MappingCone.ofLine f a₀ x₀ (a.2, p.2)) :
        SuspensionSpace (coneSpace f a₀ x₀) (coneBase f a₀ x₀) n))
      (fun a b h => Quot.sound
        ⟨h.1.imp_right fun (e : a.2 = a₀) => (congrArg (fun z => MappingCone.ofLine f a₀ x₀
            (z, p.2)) e).trans (MappingCone.ofLine_base p.2),
          h.2.imp_right fun (e : b.2 = a₀) => (congrArg (fun z => MappingCone.ofLine f a₀ x₀
            (z, p.2)) e).trans (MappingCone.ofLine_base p.2)⟩) p.1,
    isQuotientMap_quot_mk.continuous_lift_prod_left (continuous_quot_mk.comp
      ((continuous_fst.comp continuous_fst).prodMk ((MappingCone.ofLine f a₀ x₀).continuous.comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))⟩

/-- The homotopy carried by the cone, on suspension spectra. -/
def coneHomotopy : suspensionSpectrum A a₀ ⟶
    (suspensionSpectrum (coneSpace f a₀ x₀) (coneBase f a₀ x₀)).paths where
  app n := (coneLineMap f n).curry
  map_base n := ContinuousMap.ext fun s =>
    congrArg (fun z => (Quot.mk _ (_, z) :
      SuspensionSpace (coneSpace f a₀ x₀) (coneBase f a₀ x₀) n)) (MappingCone.ofLine_base s)
  comm n t x := by
    induction x using Quot.ind with
    | mk a => rfl

/-- The mapping cone of the map of suspension spectra maps to the suspension spectrum of the
mapping cone. -/
def coneComparison :
    cofibre (suspensionMap f hf) ⟶ suspensionSpectrum (coneSpace f a₀ x₀) (coneBase f a₀ x₀) :=
  cofibreDesc (suspensionMap f hf) (coneInclusion f a₀ x₀) (coneHomotopy f)
    (Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x => by
      induction x using Quot.ind with
      | mk a =>
        exact congrArg (fun z => (Quot.mk _ (a.1, z) :
          SuspensionSpace (coneSpace f a₀ x₀) (coneBase f a₀ x₀) n)) (MappingCone.ofLine_zero a.2)))
    (Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x => by
      induction x using Quot.ind with
      | mk a =>
        refine (congrArg (fun z => (Quot.mk _ (a.1, z) :
          SuspensionSpace (coneSpace f a₀ x₀) (coneBase f a₀ x₀) n))
            (MappingCone.ofLine_one a.2)).trans ?_
        exact Quot.sound ⟨Or.inr rfl, Or.inr rfl⟩))

theorem cofibreInclusion_comp_coneComparison :
    cofibreInclusion (suspensionMap f hf) ≫ coneComparison f hf = coneInclusion f a₀ x₀ :=
  rfl

/-- The inverse of the comparison on the points of the cube and of the cone. -/
def coneComparisonInv (n : ℕ) (a : (Fin n → I) × coneSpace f a₀ x₀) :
    CofibreSpace (suspensionMap f hf) n :=
  Quot.lift (Sum.elim
      (fun p => coneMap (suspensionMap f hf) n (p.2, Quot.mk _ (a.1, p.1)))
      fun x => coneTarget (suspensionMap f hf) n (Quot.mk _ (a.1, x))) (by
    rintro _ _ ⟨b, τ, rfl, ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩⟩
    · exact coneMap_zero _ _
    · exact (coneMap_one _ _).trans (congrArg (coneTarget _ n)
        ((mk_eq_base_iff X x₀ n (a.1, x₀)).2 (Or.inr rfl)).symm)
    · exact (congrArg (fun z => coneMap (suspensionMap f hf) n (τ, z))
        ((mk_eq_base_iff A _ n (a.1, b)).2 (Or.inr rfl))).trans ((coneMap_base _ _).trans
          (congrArg (coneTarget _ n) ((mk_eq_base_iff X x₀ n (a.1, x₀)).2 (Or.inr rfl)).symm))) a.2

theorem coneComparisonInv_of_isCollapsed {n : ℕ} {a : (Fin n → I) × coneSpace f a₀ x₀}
    (h : IsCollapsed (coneSpace f a₀ x₀) (coneBase f a₀ x₀) n a) :
    coneComparisonInv f hf n a =
      coneTarget (suspensionMap f hf) n ((suspensionSpectrum X x₀).base n) := by
  obtain ⟨y, c⟩ := a
  rcases h with hy | rfl
  · induction c using MappingCone.induction with
    | line b τ =>
      exact (congrArg (fun z => coneMap (suspensionMap f hf) n (τ, z))
        ((mk_eq_base_iff A a₀ n (y, b)).2 (Or.inl hy))).trans (coneMap_base _ _)
    | target x =>
      exact congrArg (coneTarget _ n) ((mk_eq_base_iff X x₀ n (y, x)).2 (Or.inl hy))
  · exact congrArg (coneTarget _ n) ((mk_eq_base_iff X x₀ n (y, x₀)).2 (Or.inr rfl))

theorem continuous_coneComparisonInv (n : ℕ) : Continuous (coneComparisonInv f hf n) := by
  refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
  refine Homeomorph.prodSumDistrib.symm.comp_continuous_iff'.1 ?_
  exact continuous_sum_dom.2
    ⟨(coneMap _ n).continuous.comp ((continuous_snd.comp continuous_snd).prodMk
        (continuous_quot_mk.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))),
      (coneTarget _ n).continuous.comp continuous_quot_mk⟩

/-- The suspension spectrum of the mapping cone is the mapping cone of the map of suspension
spectra. -/
theorem stableEquivalences_coneComparison : stableEquivalences (coneComparison f hf) := by
  refine stableEquivalences_of_levelwiseInverse _ (fun n => ⟨Quot.lift (coneComparisonInv f hf n)
    (fun a b h => (coneComparisonInv_of_isCollapsed f hf h.1).trans
      (coneComparisonInv_of_isCollapsed f hf h.2).symm),
    continuous_quot_lift _ (continuous_coneComparisonInv f hf n)⟩) (fun n c => ?_) fun n y => ?_
  · induction c using cofibre_induction with
    | cone s x =>
      induction x using Quot.ind with
      | mk a => rfl
    | target y =>
      induction y using Quot.ind with
      | mk a => rfl
  · induction y using Quot.ind with
    | mk a =>
      obtain ⟨y, c⟩ := a
      induction c using MappingCone.induction with
      | line b τ => rfl
      | target x => rfl

/-- The stable homotopy of the mapping cone of the map of suspension spectra, read in the
suspension spectrum of the mapping cone. -/
def coneHomotopyEquiv (k : ℤ) : (cofibre (suspensionMap f hf)).StableHomotopyGroup k ≃+
    (suspensionSpectrum (coneSpace f a₀ x₀) (coneBase f a₀ x₀)).StableHomotopyGroup k :=
  AddEquiv.ofBijective (stableHomotopyHom (coneComparison f hf) k)
    (stableEquivalences_coneComparison f hf k)

/-- The boundary of the exact sequence of a mapping cone. -/
def coneBoundary (k : ℤ) :
    (suspensionSpectrum (coneSpace f a₀ x₀) (coneBase f a₀ x₀)).StableHomotopyGroup k →+
      (suspensionSpectrum A a₀).StableHomotopyGroup (k - ((1 : ℕ) : ℤ)) :=
  ((AddMonoidHom.mk' ((suspensionSpectrum A a₀).ofShift 1 k) ofShift_add).comp
    (cofibreBoundary (suspensionMap f hf) k)).comp (coneHomotopyEquiv f hf k).symm.toAddMonoidHom

theorem coneBoundary_apply (k : ℤ)
    (c : (cofibre (suspensionMap f hf)).StableHomotopyGroup k) :
    coneBoundary f hf k (stableHomotopyMap (coneComparison f hf) k c) =
      (suspensionSpectrum A a₀).ofShift 1 k (cofibreBoundary (suspensionMap f hf) k c) :=
  congrArg (fun z => (suspensionSpectrum A a₀).ofShift 1 k
    (cofibreBoundary (suspensionMap f hf) k z)) ((coneHomotopyEquiv f hf k).symm_apply_apply c)

include hf in
/-- Exactness at the target. -/
theorem exact_suspensionMap_coneInclusion (k : ℤ) :
    Function.Exact (stableHomotopyMap (suspensionMap f hf) k)
      (stableHomotopyMap (coneInclusion f a₀ x₀) k) := fun c => by
  rw [← exact_map_cofibreInclusion (suspensionMap f hf) k c,
    ← cofibreInclusion_comp_coneComparison f hf, stableHomotopyMap_comp, Function.comp_apply]
  exact map_eq_zero_iff _ (coneHomotopyEquiv f hf k).injective

/-- Exactness at the cone. -/
theorem exact_coneInclusion_boundary (k : ℤ) :
    Function.Exact (stableHomotopyMap (coneInclusion f a₀ x₀) k) (coneBoundary f hf k) := by
  intro c
  obtain ⟨c, rfl⟩ := (stableEquivalences_coneComparison f hf k).2 c
  rw [coneBoundary_apply, ← cofibreInclusion_comp_coneComparison f hf, stableHomotopyMap_comp]
  refine Iff.trans ?_ ((exact_cofibreInclusion_boundary (suspensionMap f hf) k c).trans ⟨?_, ?_⟩)
  · exact map_eq_zero_iff (AddMonoidHom.mk' ((suspensionSpectrum A a₀).ofShift 1 k) ofShift_add)
      ((suspensionSpectrum A a₀).shiftHomotopyEquiv 1 k).injective
  · rintro ⟨d, rfl⟩
    exact ⟨d, rfl⟩
  · rintro ⟨d, hd⟩
    exact ⟨d, (stableEquivalences_coneComparison f hf k).1 hd⟩

/-- Exactness at the source. -/
theorem exact_coneBoundary_suspensionMap (k : ℤ) :
    Function.Exact (coneBoundary f hf k)
      (stableHomotopyMap (suspensionMap f hf) (k - ((1 : ℕ) : ℤ))) := by
  intro c
  obtain ⟨d, rfl⟩ := ((suspensionSpectrum A a₀).shiftHomotopyEquiv 1 k).surjective c
  change stableHomotopyMap _ _ ((suspensionSpectrum A a₀).ofShift 1 k d) = 0 ↔
    (suspensionSpectrum A a₀).ofShift 1 k d ∈ _
  rw [← ofShift_shiftMap]
  refine Iff.trans ?_ ((exact_cofibreBoundary_shiftMap (suspensionMap f hf) k d).trans ⟨?_, ?_⟩)
  · exact map_eq_zero_iff (AddMonoidHom.mk' ((suspensionSpectrum X x₀).ofShift 1 k) ofShift_add)
      ((suspensionSpectrum X x₀).shiftHomotopyEquiv 1 k).injective
  · rintro ⟨e, rfl⟩
    exact ⟨_, coneBoundary_apply f hf k e⟩
  · rintro ⟨e, he⟩
    exact ⟨(coneHomotopyEquiv f hf k).symm e,
      ((suspensionSpectrum A a₀).shiftHomotopyEquiv 1 k).injective he⟩

end StableHomotopy

end Canon

end
