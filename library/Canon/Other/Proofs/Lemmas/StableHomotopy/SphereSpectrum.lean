import Canon.Other.Proofs.StableHomotopy.Spectrum
import Canon.Other.Proofs.Lemmas.StableHomotopy.NullClass
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.CubeSphere

/-!
# The sphere spectrum and spectra concentrated in one level

The `n`-th space of the sphere spectrum is the cube with its boundary collapsed. Its zeroth stable
homotopy has a class other than the base one, since no sphere is contractible.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy
open LinkHomology

/-- The suspension coordinate put in front of a point of the cube. -/
def sphereStructure (n : ℕ) (t : I) : SphereWedge n Unit → SphereWedge (n + 1) Unit :=
  Quot.lift (Sum.elim (fun z => SphereWedge.mk () (Fin.cons t z.2)) fun _ => SphereWedge.base) <| by
    rintro a b ⟨⟨x, p⟩, rfl, rfl, i, hi⟩
    exact SphereWedge.mk_eq_base ⟨i.succ, by simpa using hi⟩

theorem continuous_sphereStructure (n : ℕ) :
    Continuous fun q : I × SphereWedge n Unit => sphereStructure n q.1 q.2 := by
  let F : SphereWedge n Unit → C(I, SphereWedge (n + 1) Unit) :=
    Quot.lift (Sum.elim
      (fun z => ⟨fun t => SphereWedge.mk () (Fin.cons t z.2), (SphereWedge.continuous_mk _).comp
        (Continuous.finCons continuous_id continuous_const)⟩)
      fun _ => ContinuousMap.const I SphereWedge.base) <| by
    rintro a b ⟨⟨x, p⟩, rfl, rfl, i, hi⟩
    ext t
    exact SphereWedge.mk_eq_base ⟨i.succ, by simpa using hi⟩
  have hF : Continuous F := by
    refine continuous_quot_lift _ (Continuous.sumElim ?_ continuous_const)
    refine continuous_sigma fun _ => ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (SphereWedge.continuous_mk _).comp (Continuous.finCons continuous_snd continuous_fst)
  refine ((hF.comp continuous_snd).eval continuous_fst).congr ?_
  rintro ⟨t, x⟩
  induction x using Quot.ind with
  | mk x => rcases x with z | u <;> rfl

/-- The sphere spectrum `S⁰`. -/
def sphereSpectrum : Spectrum where
  space n := sphereWedge n Unit
  base n := SphereWedge.base
  structureMap n := ⟨fun q => sphereStructure n q.1 q.2, continuous_sphereStructure n⟩
  structureMap_collapse n t x h := by
    induction x using Quot.ind with
    | mk x =>
      rcases x with ⟨u, p⟩ | u
      · rcases h with h | h | h
        · exact SphereWedge.mk_eq_base ⟨0, Or.inl (by simpa using h)⟩
        · exact SphereWedge.mk_eq_base ⟨0, Or.inr (by simpa using h)⟩
        · exact congrArg (sphereStructure n t) h
      · rfl

/-- The class of the identity of the `n`-sphere, as a representative in degree zero. -/
def sphereRepresentative (n : ℕ) : sphereSpectrum.Representative 0 :=
  ⟨n, n, by simp, ⟨⟨SphereWedge.mk (), SphereWedge.continuous_mk ()⟩,
    fun _ hy => SphereWedge.mk_eq_base hy⟩⟩

theorem suspend_sphereRepresentative (n : ℕ) :
    (sphereRepresentative n).suspend = sphereRepresentative (n + 1) := by
  refine congrArg (fun g => (⟨n + 1, n + 1, by simp, g⟩ : sphereSpectrum.Representative 0)) ?_
  ext y
  exact congrArg (SphereWedge.mk (X := Unit) ()) (Fin.cons_self_tail y)

/-- The identity of a sphere is not homotopic to the constant loop. -/
theorem not_homotopic_sphereRepresentative (n : ℕ) :
    ¬ GenLoop.Homotopic (sphereRepresentative n).loop GenLoop.const := by
  rintro ⟨H⟩
  apply not_contractibleSpace_sphereWedge n
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨SphereWedge.base, ⟨?_⟩⟩
  let F : SphereWedge n Unit → C(I, SphereWedge n Unit) :=
    Quot.lift (Sum.elim
      (fun z => ⟨fun t => H (t, z.2), (map_continuous H).comp
        (continuous_id.prodMk continuous_const)⟩)
      fun _ => ContinuousMap.const I SphereWedge.base) <| by
    rintro a b ⟨⟨x, p⟩, rfl, rfl, i, hi⟩
    ext t
    exact (H.eq_fst t ⟨i, hi⟩).trans (SphereWedge.mk_eq_base ⟨i, hi⟩)
  have hF : Continuous F := by
    refine continuous_quot_lift _ (Continuous.sumElim ?_ continuous_const)
    refine continuous_sigma fun _ => ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (map_continuous H).comp (continuous_snd.prodMk continuous_fst)
  refine ⟨⟨fun q => F q.2 q.1, (hF.comp continuous_snd).eval continuous_fst⟩, fun x => ?_, fun x => ?_⟩
  · induction x using Quot.ind with
    | mk x =>
      rcases x with ⟨⟨⟩, p⟩ | u
      · exact H.apply_zero p
      · rfl
  · induction x using Quot.ind with
    | mk x =>
      rcases x with ⟨⟨⟩, p⟩ | u
      · exact H.apply_one p
      · rfl

theorem suspendIter_sphereRepresentative (n : ℕ) :
    ∀ j, (sphereRepresentative n).suspendIter j = sphereRepresentative (n + j)
  | 0 => rfl
  | j + 1 => (congrArg Spectrum.Representative.suspend (suspendIter_sphereRepresentative n j)).trans
      (suspend_sphereRepresentative (n + j))

/-- The class of the identity of the spheres is not the class of the constant loops. -/
theorem sphereClass_ne_base :
    Spectrum.StableHomotopyGroup.mk (sphereRepresentative 0) ≠
      Spectrum.StableHomotopyGroup.mk ⟨0, 0, rfl, GenLoop.const⟩ := by
  intro h
  have h₂ : Spectrum.IsEventuallyNull
      (⟨0, 0, rfl, GenLoop.const⟩ : sphereSpectrum.Representative 0) := ⟨0, .refl _⟩
  obtain ⟨j, hj⟩ := (congrArg Spectrum.isNullClass h).mpr h₂
  rw [suspendIter_sphereRepresentative] at hj
  exact not_homotopic_sphereRepresentative _ hj

/-- The spectrum with the space `X` in level zero and a point in every other level. -/
def levelZeroSpectrum (X : TopCat.{0}) (x : X) : Spectrum where
  space
    | 0 => X
    | _ + 1 => TopCat.of PUnit
  base
    | 0 => x
    | _ + 1 => PUnit.unit
  structureMap _ := ContinuousMap.const _ PUnit.unit
  structureMap_collapse _ _ _ _ := rfl

/-- The stable homotopy of a spectrum concentrated in level zero is trivial. -/
theorem subsingleton_levelZeroSpectrum (X : TopCat.{0}) (x : X) (k : ℤ) :
    Subsingleton ((levelZeroSpectrum X x).StableHomotopyGroup k) := by
  refine Spectrum.subsingleton_stableHomotopyGroup fun a => ⟨1, ?_⟩
  exact GenLoop.Homotopic.refl _

/-- The standard loop of the circle, read in the first space of the sphere spectrum. -/
def circleLoop : Path (sphereSpectrum.base 1) (sphereSpectrum.base 1) where
  toFun s := SphereWedge.mk () fun _ => s
  continuous_toFun := (SphereWedge.continuous_mk _).comp (continuous_pi fun _ => continuous_id)
  source' := SphereWedge.mk_eq_base ⟨0, Or.inl rfl⟩
  target' := SphereWedge.mk_eq_base ⟨0, Or.inr rfl⟩

/-- The standard loop of the circle differs from its reverse. -/
theorem circleLoop_ne_symm : circleLoop.symm ≠ circleLoop := by
  intro h
  have h' := congrArg (fun p : Path _ _ => p ⟨1 / 4, by norm_num, by norm_num⟩) h
  let φ : SphereWedge 1 Unit → ℝ :=
    Quot.lift (Sum.elim (fun z => (z.2 0 : ℝ) ^ 2 * (1 - (z.2 0 : ℝ))) fun _ => 0) <| by
      rintro a b ⟨⟨x, p⟩, rfl, rfl, i, hi⟩
      obtain rfl := Subsingleton.elim i 0
      rcases hi with hi | hi <;> dsimp at hi <;> simp [hi]
  have := congrArg φ h'
  simp [φ, circleLoop, Path.symm, SphereWedge.mk, unitInterval.symm] at this
  change (1 - (4 : ℝ)⁻¹) ^ 2 * (1 - (1 - (4 : ℝ)⁻¹)) = ((4 : ℝ)⁻¹) ^ 2 * (1 - (4 : ℝ)⁻¹) at this
  norm_num at this

end StableHomotopy

end Canon

end
