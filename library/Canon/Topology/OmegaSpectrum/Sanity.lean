import Canon.Topology.OmegaSpectrum
import Canon.Lemmas.Export.Higher.WeakHomotopyEquiv
import Canon.Lemmas.FoundationalLemmas.EilenbergMacLaneSpectrum.OmegaStages
import Canon.Lemmas.FoundationalLemmas.OmegaExamples.HomotopyEquivalenceExample
import Canon.Lemmas.FoundationalLemmas.SpectrumHardening.DisconnectedFirstSpace
import Canon.Lemmas.Topology.LoopSpaceComponents
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Circle

/-!
# Tests for Ω-spectra

Every sequence of real topological vector spaces, pointed by the origins, is an Ω-spectrum, and
so is the sequence of one-point spaces; the replacement of the sphere spectrum is one with a
homotopy group other than trivial, and a space of positive index of an Ω-spectrum need not be
path connected; an Ω-spectrum can be shifted, and a pointed space with
a pointed homotopy equivalence to the loop space of its 0-space can be put in front of it. The
structure maps send the base points to constant loops. The path components of each space of an
Ω-spectrum are the elements of the fundamental group of the next space, the component of the
base point being the neutral element; hence a space whose successor is totally disconnected is
contractible, and the sequence that is constantly a two-point discrete space is not an
Ω-spectrum. The points of a totally disconnected space `S_q` are the elements of the fundamental
group of `S_{q+1}`, so that an Ω-spectrum whose 0-space is the discrete space of the integers has
a 1-space with infinite fundamental group; and the sequence that is constantly a circle is not
an Ω-spectrum, since the circle is path connected and its fundamental group is not trivial.
-/

namespace Topology.OmegaSpectrumSanity

open Topology
open scoped Topology.Homotopy ContinuousMap unitInterval

universe u

/-! ### Examples -/

/-- Every sequence of real topological vector spaces, pointed by their origins, carries the
structure of an Ω-spectrum: the spaces and their loop spaces are contractible. -/
theorem exists_space_homeomorph_of_module (E : ℕ → Type u) [∀ q, AddCommGroup (E q)]
    [∀ q, Module ℝ (E q)] [∀ q, TopologicalSpace (E q)] [∀ q, ContinuousAdd (E q)]
    [∀ q, ContinuousSMul ℝ (E q)] :
    ∃ X : OmegaSpectrum.{u}, ∀ q, ∃ e : X.space q ≃ₜ E q, e (X.base q) = 0 := by
  have h : ∀ q, ContractibleSpace (Ω (E q) 0) := fun q => Path.contractibleSpace_zero (E q)
  exact
    ⟨{ space := E, base := fun _ => 0,
        equiv := fun q => ContractibleSpace.constHomotopyEquiv 0 (Path.refl 0),
        equiv_base := fun _ => rfl },
      fun q => ⟨Homeomorph.refl _, rfl⟩⟩

/-- The sequence of the lines `ℝ, ℝ, ℝ, …`, pointed by the origin, is an Ω-spectrum. -/
theorem exists_space_homeomorph_real :
    ∃ X : OmegaSpectrum.{0}, ∀ q, ∃ e : X.space q ≃ₜ ℝ, e (X.base q) = 0 :=
  exists_space_homeomorph_of_module fun _ => ℝ

/-- The sequence of one-point spaces is an Ω-spectrum. -/
theorem exists_space_homeomorph_punit :
    ∃ X : OmegaSpectrum.{0}, ∀ q, Nonempty (X.space q ≃ₜ PUnit.{1}) := by
  have : Unique (Ω PUnit.{1} PUnit.unit) :=
    { default := Path.refl _, uniq := fun p => Subsingleton.elim _ _ }
  exact
    ⟨{ space := fun _ => PUnit.{1}, base := fun _ => PUnit.unit,
        equiv := fun _ => ContractibleSpace.constHomotopyEquiv PUnit.unit (Path.refl PUnit.unit),
        equiv_base := fun _ => rfl },
      fun q => ⟨Homeomorph.refl _⟩⟩

/-- An Ω-spectrum need not consist of contractible spaces: in the replacement of the sphere
spectrum some `π_q (S_q)`, `q ≥ 1`, is not trivial and some space is not contractible. -/
theorem exists_nontrivial_homotopyGroup :
    ∃ X : OmegaSpectrum.{0}, (∃ q : ℕ, 0 < q ∧ Nontrivial (π_ q (X.space q) (X.base q))) ∧
      ∃ q : ℕ, ¬ContractibleSpace (X.space q) :=
  ⟨FoundationalLemmas.OmegaExamples.sphereReplacement,
    FoundationalLemmas.OmegaExamples.exists_nontrivial_homotopyGroup_sphereReplacement,
    FoundationalLemmas.OmegaExamples.exists_not_contractibleSpace_sphereReplacement⟩

/-- No connectivity is part of the notion: the space of index one of an Ω-spectrum need not be
path connected. -/
theorem exists_one_not_joined :
    ∃ (X : OmegaSpectrum.{0}) (x : X.space 1), ¬Joined x (X.base 1) :=
  FoundationalLemmas.SpectrumHardening.exists_omegaSpectrum_one_not_joined.{0}

/-! ### Operations -/

/-- The spaces `S_1, S_2, S_3, …` of an Ω-spectrum form an Ω-spectrum. -/
theorem exists_shift (X : OmegaSpectrum.{u}) :
    ∃ Y : OmegaSpectrum.{u}, ∀ q, ∃ e : Y.space q ≃ₜ X.space (q + 1),
      e (Y.base q) = X.base (q + 1) :=
  ⟨{ space := fun q => X.space (q + 1), base := fun q => X.base (q + 1),
      equiv := fun q => X.equiv (q + 1), equiv_base := fun q => X.equiv_base (q + 1) },
    fun _ => ⟨Homeomorph.refl _, rfl⟩⟩

/-- A pointed space with a homotopy equivalence to the loop space of the 0-space of an
Ω-spectrum that sends the base point to the constant loop can be put in front of it. -/
theorem exists_cons (X : OmegaSpectrum.{u}) (T : Type u) [TopologicalSpace T] (t : T)
    (e : T ≃ₕ Ω (X.space 0) (X.base 0)) (he : e t = Path.refl (X.base 0)) :
    ∃ Y : OmegaSpectrum.{u}, Nonempty (Y.space 0 ≃ₜ T) ∧
      ∀ q, Nonempty (Y.space (q + 1) ≃ₜ X.space q) :=
  ⟨{ space := fun q => Nat.casesOn q T X.space,
      topologicalSpace := fun q =>
        Nat.casesOn q (inferInstanceAs (TopologicalSpace T))
          (fun q => inferInstanceAs (TopologicalSpace (X.space q))),
      base := fun q => Nat.casesOn q t X.base,
      equiv := fun q => Nat.casesOn q e X.equiv,
      equiv_base := fun q => Nat.casesOn q he X.equiv_base },
    ⟨Homeomorph.refl _⟩, fun _ => ⟨Homeomorph.refl _⟩⟩

/-- The sequence `{pt}, ℝ, ℝ, ℝ, …` is an Ω-spectrum: the loop space of the line is
contractible, although it is not a point. -/
theorem exists_space_zero_homeomorph_punit :
    ∃ X : OmegaSpectrum.{0}, Nonempty (X.space 0 ≃ₜ PUnit.{1}) ∧
      ∀ q, Nonempty (X.space (q + 1) ≃ₜ ℝ) := by
  have := Path.contractibleSpace_zero ℝ
  let X : OmegaSpectrum.{0} :=
    { space := fun q => Nat.casesOn q PUnit.{1} fun _ => ℝ,
      topologicalSpace := fun q =>
        Nat.casesOn q (inferInstanceAs (TopologicalSpace PUnit.{1}))
          (fun _ => inferInstanceAs (TopologicalSpace ℝ)),
      base := fun q => Nat.casesOn q PUnit.unit fun _ => (0 : ℝ),
      equiv := fun q =>
        Nat.casesOn q (ContractibleSpace.constHomotopyEquiv PUnit.unit (Path.refl (0 : ℝ)))
          fun _ => ContractibleSpace.constHomotopyEquiv (0 : ℝ) (Path.refl (0 : ℝ)),
      equiv_base := fun q => Nat.casesOn q rfl fun _ => rfl }
  exact ⟨X, ⟨Homeomorph.refl PUnit.{1}⟩, fun _ => ⟨Homeomorph.refl ℝ⟩⟩

/-! ### Properties -/

/-- The loop that corresponds to the base point of `S_q` stays at the base point of
`S_{q+1}`. -/
theorem equiv_base_apply (X : OmegaSpectrum.{u}) (q : ℕ) (t : I) :
    X.equiv q (X.base q) t = X.base (q + 1) := by
  rw [X.equiv_base q]
  rfl

/-- The bijection between the path components of the space `S_q` of an Ω-spectrum and the
elements of the fundamental group of `S_{q+1}` at its base point: a path component of `S_q`
goes to a path component of the loop space of `S_{q+1}`, which is a homotopy class of loops. -/
def componentsEquiv (X : OmegaSpectrum.{u}) (q : ℕ) :
    ZerothHomotopy (X.space q) ≃ FundamentalGroup (X.space (q + 1)) (X.base (q + 1)) :=
  (X.equiv q).zerothHomotopyEquiv.trans (Path.zerothHomotopyEquivFundamentalGroup _)

/-- The path component of the base point of `S_q` corresponds to the neutral element of the
fundamental group of `S_{q+1}`. -/
theorem componentsEquiv_mk_base (X : OmegaSpectrum.{u}) (q : ℕ) :
    componentsEquiv X q (ZerothHomotopy.mk (X.base q)) = 1 :=
  congrArg (fun γ : Ω (X.space (q + 1)) (X.base (q + 1)) =>
    Path.zerothHomotopyEquivFundamentalGroup _ (ZerothHomotopy.mk γ)) (X.equiv_base q)

/-- The loop in `S_{q+1}` that corresponds to a point of `S_q` is null homotopic exactly when the
point can be joined to the base point of `S_q`. -/
theorem homotopic_refl_iff_joined_base (X : OmegaSpectrum.{u}) (q : ℕ) (x : X.space q) :
    Path.Homotopic (X.equiv q x) (Path.refl (X.base (q + 1))) ↔ Joined x (X.base q) := by
  rw [← Path.joined_iff_homotopic, ← X.equiv_base q]
  refine ⟨fun h => ?_, fun h => h.map (X.equiv q).continuous⟩
  exact Quotient.exact ((X.equiv q).zerothHomotopyEquiv.injective (Quotient.sound h))

/-- The space `S_q` of an Ω-spectrum is path connected exactly when the fundamental group of
`S_{q+1}` at its base point is trivial. -/
theorem pathConnectedSpace_iff_subsingleton_fundamentalGroup (X : OmegaSpectrum.{u}) (q : ℕ) :
    PathConnectedSpace (X.space q) ↔
      Subsingleton (FundamentalGroup (X.space (q + 1)) (X.base (q + 1))) := by
  rw [pathConnectedSpace_iff_zerothHomotopy]
  constructor
  · rintro ⟨-, h⟩
    exact (componentsEquiv X q).symm.subsingleton
  · intro h
    exact ⟨⟨ZerothHomotopy.mk (X.base q)⟩, (componentsEquiv X q).subsingleton⟩

/-- If the space `S_{q+1}` of an Ω-spectrum is totally disconnected, then `S_q` is
contractible: the loop space of `S_{q+1}` is a point. -/
theorem contractibleSpace_of_totallyDisconnectedSpace (X : OmegaSpectrum.{u}) (q : ℕ)
    [TotallyDisconnectedSpace (X.space (q + 1))] : ContractibleSpace (X.space q) := by
  have : Unique (Ω (X.space (q + 1)) (X.base (q + 1))) :=
    { default := Path.refl _, uniq := fun p => Subsingleton.elim _ _ }
  exact (X.equiv q).contractibleSpace

/-- If the space `S_q` of an Ω-spectrum is totally disconnected, for instance discrete, then its
points correspond to the elements of the fundamental group of `S_{q+1}` at its base point. -/
theorem bijective_componentsEquiv_mk (X : OmegaSpectrum.{u}) (q : ℕ)
    [TotallyDisconnectedSpace (X.space q)] :
    Function.Bijective fun x : X.space q => componentsEquiv X q (ZerothHomotopy.mk x) := by
  refine (componentsEquiv X q).bijective.comp ⟨fun x y h => ?_, Quotient.mk_surjective⟩
  obtain ⟨p⟩ := Quotient.exact h
  have hr : (Set.range p).Subsingleton := (isPreconnected_range p.continuous).subsingleton
  simpa using hr ⟨0, rfl⟩ ⟨1, rfl⟩

/-- An Ω-spectrum whose 0-space is the discrete space of the integers has a 1-space whose
fundamental group at the base point is infinite: the 1-space is not simply connected, and the
spectrum is not made of contractible spaces. -/
theorem infinite_fundamentalGroup_of_homeomorph_int (X : OmegaSpectrum.{0})
    (e : X.space 0 ≃ₜ ℤ) : Infinite (FundamentalGroup (X.space 1) (X.base 1)) := by
  have : TotallyDisconnectedSpace (X.space 0) := e.symm.totallyDisconnectedSpace
  have : Infinite (X.space 0) := Infinite.of_injective e.symm e.symm.injective
  exact Infinite.of_injective _ (bijective_componentsEquiv_mk X 0).injective

/-- The homotopy groups shift by one: `π_m (S_q)` corresponds to `π_{m+1} (S_{q+1})`, at the base
points, for every `m`. -/
theorem nonempty_homotopyGroup_equiv (X : OmegaSpectrum.{0}) (q m : ℕ) :
    Nonempty (π_ m (X.space q) (X.base q) ≃ π_ (m + 1) (X.space (q + 1)) (X.base (q + 1))) := by
  have hw := Export.isWeakHomotopyEquiv_of_homotopic (X.equiv q).toFun (X.equiv q).invFun
    (X.equiv q).left_inv (X.equiv q).right_inv
  have h : Nonempty (π_ m (X.space q) (X.base q) ≃
      π_ m (Ω (X.space (q + 1)) (X.base (q + 1))) ((X.equiv q).toFun (X.base q))) :=
    ⟨Equiv.ofBijective _ (hw.2 m (X.base q))⟩
  rw [show (X.equiv q).toFun (X.base q) = Path.refl (X.base (q + 1)) from X.equiv_base q] at h
  obtain ⟨e⟩ := h
  exact ⟨e.trans (FoundationalLemmas.EilenbergMacLaneSpectrum.cubesOfLoops _ m)⟩

/-! ### Sequences that are not Ω-spectra -/

/-- The sequence that is constantly a two-point discrete space is not an Ω-spectrum, whatever
the base points: the loop space of a discrete space is a point, and a two-point discrete space
is not contractible. -/
theorem not_forall_space_homeomorph_bool (X : OmegaSpectrum.{0}) :
    ¬∀ q, Nonempty (X.space q ≃ₜ Bool) := by
  intro h
  have : TotallyDisconnectedSpace (X.space (0 + 1)) := (h 1).some.symm.totallyDisconnectedSpace
  have := contractibleSpace_of_totallyDisconnectedSpace X 0
  have : ContractibleSpace Bool := (h 0).some.symm.contractibleSpace
  obtain ⟨p⟩ := PathConnectedSpace.joined true false
  have hr : (Set.range p).Subsingleton := (isPreconnected_range p.continuous).subsingleton
  simpa using hr ⟨0, rfl⟩ ⟨1, rfl⟩

/-- The sequence that is constantly a circle is not an Ω-spectrum, whatever the base points and
the maps: the circle is path connected, so that the fundamental group of the next space, again
a circle, would be trivial, and the fundamental group of the circle is infinite cyclic. -/
theorem not_forall_space_homeomorph_circle (X : OmegaSpectrum.{0}) :
    ¬∀ q, Nonempty (X.space q ≃ₜ Circle) := by
  intro h
  obtain ⟨e0⟩ := h 0
  obtain ⟨e1⟩ := h 1
  have h0 : PathConnectedSpace (X.space 0) :=
    e0.symm.surjective.pathConnectedSpace e0.symm.continuous
  have hs := (pathConnectedSpace_iff_subsingleton_fundamentalGroup X 0).mp h0
  let f : FundamentalGroup (X.space (0 + 1)) (X.base (0 + 1)) ≃* Multiplicative ℤ :=
    (MulEquiv.ofBijective (FundamentalGroup.map (e1 : C(X.space 1, Circle)) (X.base 1))
      (FundamentalGroup.map_homeomorph_bijective e1 (X.base 1))).trans
      (Circle.fundamentalGroupEquiv _)
  have h1 : f.symm (Multiplicative.ofAdd 1) = f.symm (Multiplicative.ofAdd 0) :=
    Subsingleton.elim _ _
  exact one_ne_zero (Multiplicative.ofAdd.injective (f.symm.injective h1))

end Topology.OmegaSpectrumSanity
