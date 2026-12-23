import Canon.Topology.Spectrum
import Canon.Lemmas.FoundationalLemmas.SpectrumHardening.DisconnectedFirstSpace
import Canon.Lemmas.FoundationalLemmas.StrictSpectrum.Sphere
import Canon.Lemmas.Topology.IndiscreteLoops
import Canon.Topology.OmegaSpectrum.Sanity
import Canon.AlgebraicTopology.CellularHomology.Basic

/-!
# Tests for spectra

The reduced suspension collapses exactly the points over the base point and at the ends of the
interval, and it is the reduced suspension that the library already has. The pointed maps
`ΣX → Y` correspond to the pointed maps `X → ΩY`, a map `s` to the map `x ↦ (θ ↦ s [x, θ])`,
so that the adjoint of the structure map of a spectrum is a pointed map; the structure map is
determined by the adjoint, and every sequence of pointed homeomorphisms `X_n ≃ₜ ΩX_{n+1}` is the
sequence of adjoints of one spectrum. Examples: the one-point spectrum, a spectrum with more
than one point in every space, made of an indiscrete space that is homeomorphic to its own loop
space, and the spectrification of the sphere prespectrum, whose zeroth space is not path
connected and whose first space has a fundamental group other than trivial. A spectrum can be
shifted, and it is an Ω-spectrum; the sequences that are constantly a two-point discrete space or
a circle are not spectra, and the Ω-spectrum `{pt}, ℝ, ℝ, …` is not a spectrum, its first adjoint
being a homotopy equivalence and not a homeomorphism. No connectivity
and no separation is part of the notion: a space of positive index need not be path connected,
and the spaces need not be Hausdorff.
-/

noncomputable section

namespace Topology.SpectrumSanity

open Topology
open scoped Topology.Homotopy unitInterval

universe u v

/-! ### The reduced suspension -/

section Suspension

variable {X : Type u} [TopologicalSpace X] {x₀ : X}

omit [TopologicalSpace X] in
/-- Two points of `X × [0, 1]` have the same image in the reduced suspension exactly when they
are equal or both lie over the base point or at an end of the interval. -/
theorem mk_eq_mk_iff (p q : X × I) :
    (Quot.mk _ p : ReducedSuspensionSpace X x₀) = Quot.mk _ q ↔
      p = q ∨ ((p.1 = x₀ ∨ p.2 = 0 ∨ p.2 = 1) ∧ (q.1 = x₀ ∨ q.2 = 0 ∨ q.2 = 1)) := by
  constructor
  · intro h
    have key : ∀ a b : X × I,
        Relation.EqvGen
          (fun p q : X × I => (p.1 = x₀ ∨ p.2 = 0 ∨ p.2 = 1) ∧ (q.1 = x₀ ∨ q.2 = 0 ∨ q.2 = 1))
          a b →
        a = b ∨ ((a.1 = x₀ ∨ a.2 = 0 ∨ a.2 = 1) ∧ (b.1 = x₀ ∨ b.2 = 0 ∨ b.2 = 1)) := by
      intro a b hab
      induction hab with
      | rel _ _ h => exact Or.inr h
      | refl => exact Or.inl rfl
      | symm _ _ _ ih => exact ih.imp Eq.symm And.symm
      | trans _ _ _ _ _ ih₁ ih₂ =>
        rcases ih₁ with rfl | h₁
        · exact ih₂
        · rcases ih₂ with rfl | h₂
          · exact Or.inr h₁
          · exact Or.inr ⟨h₁.1, h₂.2⟩
    exact key p q (Quot.eqvGen_exact h)
  · rintro (rfl | h)
    · rfl
    · exact Quot.sound h

/-- The points of `X × [0, 1]` that the reduced suspension sends to its base point are those
over the base point of `X` and those at the two ends of the interval. -/
theorem mk_eq_base_iff (x : X) (θ : I) :
    (Quot.mk _ (x, θ) : ReducedSuspensionSpace X x₀) = ReducedSuspensionSpace.base X x₀ ↔
      x = x₀ ∨ θ = 0 ∨ θ = 1 := by
  rw [ReducedSuspensionSpace.base, mk_eq_mk_iff]
  constructor
  · rintro (h | h)
    · exact Or.inr (Or.inl (congrArg Prod.snd h))
    · exact h.1
  · intro h
    exact Or.inr ⟨h, Or.inl rfl⟩

/-- The reduced suspension of a one-point space is a point. -/
theorem subsingleton_reducedSuspensionSpace [Subsingleton X] :
    Subsingleton (ReducedSuspensionSpace X x₀) :=
  ⟨fun a b => by
    induction a using Quot.ind with | _ p => ?_
    induction b using Quot.ind with | _ q => ?_
    exact Quot.sound ⟨Or.inl (Subsingleton.elim _ _), Or.inl (Subsingleton.elim _ _)⟩⟩

/-- The reduced suspension of the two-point discrete space, pointed by `false`, has a point other
than its base point: the middle of the segment over `true`. -/
theorem mk_true_ne_base :
    (Quot.mk _ (true, ⟨1 / 2, by norm_num, by norm_num⟩) : ReducedSuspensionSpace Bool false) ≠
      ReducedSuspensionSpace.base Bool false := by
  rw [Ne, mk_eq_base_iff]
  rintro (h | h | h)
  · exact Bool.noConfusion h
  · have := congrArg Subtype.val h
    norm_num at this
  · have := congrArg Subtype.val h
    norm_num at this

/-- The reduced suspension used for spectra is the reduced suspension of the library's cellular
homology, with the same base point. -/
theorem reducedSuspensionSpace_eq :
    ReducedSuspensionSpace X x₀ = ReducedSuspension X x₀ ∧
      HEq (ReducedSuspensionSpace.base X x₀) (ReducedSuspension.base X x₀) :=
  ⟨rfl, HEq.rfl⟩

end Suspension

/-! ### The adjunction of the reduced suspension and the loop space -/

section Adjunction

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}

/-- The adjoint of a pointed map `ΣX → Y` is a continuous map `X → ΩY`. -/
theorem continuous_loopAdjoint (s : C(ReducedSuspensionSpace X x₀, Y))
    (hs : s (ReducedSuspensionSpace.base X x₀) = y₀) : Continuous (Spectrum.loopAdjoint s hs) :=
  continuous_induced_rng.2
    (ContinuousMap.curry (s.comp ⟨Quot.mk _, continuous_quot_mk⟩)).continuous

/-- The adjoint of a pointed map `ΣX → Y` sends the base point of `X` to the constant loop, the
base point of the loop space. -/
theorem loopAdjoint_base (s : C(ReducedSuspensionSpace X x₀, Y))
    (hs : s (ReducedSuspensionSpace.base X x₀) = y₀) :
    Spectrum.loopAdjoint s hs x₀ = Path.refl y₀ := by
  refine Path.ext (funext fun θ => ?_)
  have h : (Quot.mk _ (x₀, θ) : ReducedSuspensionSpace X x₀) = ReducedSuspensionSpace.base X x₀ :=
    (mk_eq_base_iff _ _).2 (Or.inl rfl)
  show s (Quot.mk _ (x₀, θ)) = y₀
  rw [h, hs]

/-- The pointed map `ΣX → Y` that corresponds to a pointed map `t : X → ΩY`: it sends `[x, θ]`
to `t x θ`. -/
def suspensionMap (t : C(X, Ω Y y₀)) (ht : t x₀ = Path.refl y₀) :
    C(ReducedSuspensionSpace X x₀, Y) where
  toFun := Quot.lift (fun p : X × I => t p.1 p.2) (by
    have key : ∀ r : X × I, (r.1 = x₀ ∨ r.2 = 0 ∨ r.2 = 1) → t r.1 r.2 = y₀ := by
      rintro ⟨a, θ⟩ (h | rfl | rfl)
      · show t a θ = y₀
        rw [show a = x₀ from h, ht]
        rfl
      · exact (t a).source
      · exact (t a).target
    rintro p q ⟨hp, hq⟩
    rw [key p hp, key q hq])
  continuous_toFun := continuous_quot_lift _ (by
    have hc : Continuous fun a : X => ((t a : Path y₀ y₀) : C(I, Y)) :=
      continuous_induced_dom.comp t.continuous
    exact ContinuousEval.continuous_eval.comp
      ((hc.comp continuous_fst).prodMk continuous_snd))

/-- The map out of the suspension sends the class of `(x, θ)` to `t x θ`. -/
theorem suspensionMap_mk (t : C(X, Ω Y y₀)) (ht : t x₀ = Path.refl y₀) (x : X) (θ : I) :
    suspensionMap t ht (Quot.mk _ (x, θ)) = t x θ :=
  rfl

/-- The adjunction of the reduced suspension and the loop space: the pointed maps `ΣX → Y`
correspond to the pointed maps `X → ΩY`, a map `s` to the map `x ↦ (θ ↦ s [x, θ])`. -/
def adjunctionEquiv :
    {s : C(ReducedSuspensionSpace X x₀, Y) // s (ReducedSuspensionSpace.base X x₀) = y₀} ≃
      {t : C(X, Ω Y y₀) // t x₀ = Path.refl y₀} where
  toFun s := ⟨⟨Spectrum.loopAdjoint s.1 s.2, continuous_loopAdjoint s.1 s.2⟩,
    loopAdjoint_base s.1 s.2⟩
  invFun t := ⟨suspensionMap t.1 t.2, (t.1 x₀).source⟩
  left_inv s := Subtype.ext (ContinuousMap.ext fun z => by
    induction z using Quot.ind with | _ p => rfl)
  right_inv t := Subtype.ext (ContinuousMap.ext fun x => Path.ext rfl)

/-- The adjoint of `s` sends `x` to the loop `θ ↦ s [x, θ]`. -/
theorem adjunctionEquiv_apply
    (s : {s : C(ReducedSuspensionSpace X x₀, Y) // s (ReducedSuspensionSpace.base X x₀) = y₀})
    (x : X) (θ : I) : (adjunctionEquiv s).1 x θ = s.1 (Quot.mk _ (x, θ)) :=
  rfl

end Adjunction

/-! ### The adjoint structure maps -/

/-- The adjoint structure map sends `x` to the loop `θ ↦ s_n [x, θ]`. -/
theorem adjoint_apply (E : Spectrum.{u}) (n : ℕ) (x : E.space n) (θ : I) :
    E.adjoint n x θ = E.structureMap n (Quot.mk _ (x, θ)) :=
  rfl

/-- The classes `[x, θ]` of `ΣE_n` that are the base point are those over the base point of `E_n`
and those at the two ends of the interval, and the structure map sends them to the base point of
`E_{n+1}`. -/
theorem structureMap_mk_base (E : Spectrum.{u}) (n : ℕ) (x : E.space n) (θ : I) :
    ((Quot.mk _ (x, θ) : ReducedSuspensionSpace (E.space n) (E.base n)) =
        ReducedSuspensionSpace.base (E.space n) (E.base n) ↔ x = E.base n ∨ θ = 0 ∨ θ = 1) ∧
      ((x = E.base n ∨ θ = 0 ∨ θ = 1) →
        E.structureMap n (Quot.mk _ (x, θ)) = E.base (n + 1)) :=
  ⟨mk_eq_base_iff x θ, fun h =>
    (congrArg (E.structureMap n) ((mk_eq_base_iff x θ).2 h)).trans (E.structureMap_base n)⟩

/-- The adjoint structure map is a map of pointed spaces: it sends the base point of `E_n` to
the constant loop, the base point of the loop space. -/
theorem adjoint_base (E : Spectrum.{u}) (n : ℕ) :
    E.adjoint n (E.base n) = Path.refl (E.base (n + 1)) :=
  loopAdjoint_base _ _

/-- The homeomorphism `E_n ≃ₜ ΩE_{n+1}` of a spectrum. -/
def homeomorph (E : Spectrum.{u}) (n : ℕ) :
    E.space n ≃ₜ Ω (E.space (n + 1)) (E.base (n + 1)) :=
  (E.isHomeomorph_loopAdjoint n).homeomorph

/-- The homeomorphism `E_n ≃ₜ ΩE_{n+1}` is the adjoint structure map. -/
theorem homeomorph_apply (E : Spectrum.{u}) (n : ℕ) (x : E.space n) :
    homeomorph E n x = E.adjoint n x :=
  rfl

/-- The adjoint structure map is continuous and has a continuous inverse. -/
theorem exists_continuous_inverse_adjoint (E : Spectrum.{u}) (n : ℕ) :
    Continuous (E.adjoint n) ∧
      ∃ g : Ω (E.space (n + 1)) (E.base (n + 1)) → E.space n, Continuous g ∧
        Function.LeftInverse g (E.adjoint n) ∧ Function.RightInverse g (E.adjoint n) :=
  ⟨(homeomorph E n).continuous, (homeomorph E n).symm, (homeomorph E n).symm.continuous,
    (homeomorph E n).left_inv, (homeomorph E n).right_inv⟩

/-- The adjoint structure maps of a spectrum are injective. -/
theorem adjoint_injective (E : Spectrum.{u}) (n : ℕ) : Function.Injective (E.adjoint n) :=
  (homeomorph E n).injective

/-- Every loop of `E_{n+1}` at the base point is the loop `θ ↦ s_n [x, θ]` of a point `x` of
`E_n`. -/
theorem adjoint_surjective (E : Spectrum.{u}) (n : ℕ) : Function.Surjective (E.adjoint n) :=
  (homeomorph E n).surjective

/-- The structure map of a spectrum is determined by its adjoint. -/
theorem structureMap_ext (E : Spectrum.{u}) (n : ℕ)
    (s : C(ReducedSuspensionSpace (E.space n) (E.base n), E.space (n + 1)))
    (h : ∀ x θ, s (Quot.mk _ (x, θ)) = E.adjoint n x θ) : s = E.structureMap n :=
  ContinuousMap.ext fun z => by
    induction z using Quot.ind with | _ p => exact h p.1 p.2

/-! ### Spectra from homeomorphisms with loop spaces -/

/-- A sequence of pointed spaces `X_n` with homeomorphisms `h_n : X_n ≃ₜ ΩX_{n+1}` that send the
base points to the constant loops is a spectrum, with structure maps `[x, θ] ↦ h_n x θ`. -/
def ofHomeomorph (X : ℕ → Type u) [∀ n, TopologicalSpace (X n)] (x : ∀ n, X n)
    (h : ∀ n, X n ≃ₜ Ω (X (n + 1)) (x (n + 1))) (hx : ∀ n, h n (x n) = Path.refl (x (n + 1))) :
    Spectrum.{u} where
  space := X
  base := x
  structureMap n := suspensionMap (h n : C(X n, Ω (X (n + 1)) (x (n + 1)))) (hx n)
  structureMap_base n := (h n (x n)).source
  isHomeomorph_loopAdjoint n := (h n).isHomeomorph

/-- The adjoints of the spectrum of a sequence of homeomorphisms are these homeomorphisms. -/
theorem ofHomeomorph_adjoint (X : ℕ → Type u) [∀ n, TopologicalSpace (X n)] (x : ∀ n, X n)
    (h : ∀ n, X n ≃ₜ Ω (X (n + 1)) (x (n + 1))) (hx : ∀ n, h n (x n) = Path.refl (x (n + 1)))
    (n : ℕ) (a : X n) : (ofHomeomorph X x h hx).adjoint n a = h n a :=
  rfl

/-- The spectrum whose spaces are all equal to one pointed space `X` with a pointed
homeomorphism `X ≃ₜ ΩX`. -/
def periodic (X : Type u) [TopologicalSpace X] (x₀ : X) (h : X ≃ₜ Ω X x₀)
    (hx : h x₀ = Path.refl x₀) : Spectrum.{u} :=
  ofHomeomorph (fun _ => X) (fun _ => x₀) (fun _ => h) fun _ => hx

/-! ### Examples -/

/-- The one-point spectrum. -/
def point : Spectrum.{u} :=
  haveI : Unique (Ω PUnit.{u + 1} PUnit.unit) :=
    { default := Path.refl _, uniq := fun _ => Subsingleton.elim _ _ }
  periodic PUnit.{u + 1} PUnit.unit (Homeomorph.homeomorphOfUnique _ _) (Subsingleton.elim _ _)

/-- Every space of the spectrum of a point is a point. -/
theorem point_space (n : ℕ) : (point.{u}).space n = PUnit.{u + 1} :=
  rfl

/-- A spectrum of indiscrete spaces: every space is the set of the Boolean functions on the
sequences of interior points of the interval, and the adjoint sends a function `x` to the loop
that is `w ↦ x (θ, w_0, w_1, …)` at an interior point `θ`. -/
def loopSet : Spectrum.{0} :=
  periodic LoopSet LoopSet.base LoopSet.loopHomeomorph LoopSet.loop_base

/-- The adjoint structure map of `loopSet` is the loop map of `LoopSet`. -/
theorem loopSet_adjoint (n : ℕ) (x : LoopSet) : loopSet.adjoint n x = LoopSet.loop x :=
  rfl

/-- There is a spectrum none of whose spaces is a point. -/
theorem exists_nontrivial : ∃ E : Spectrum.{0}, ∀ n, Nontrivial (E.space n) :=
  ⟨loopSet, fun _ => ⟨⟨LoopSet.top, LoopSet.base, LoopSet.top_ne_base⟩⟩⟩

/-! ### Properties -/

/-- The spaces `E_1, E_2, E_3, …` of a spectrum form a spectrum. -/
def shift (E : Spectrum.{u}) : Spectrum.{u} where
  space n := E.space (n + 1)
  base n := E.base (n + 1)
  structureMap n := E.structureMap (n + 1)
  structureMap_base n := E.structureMap_base (n + 1)
  isHomeomorph_loopAdjoint n := E.isHomeomorph_loopAdjoint (n + 1)

/-- The adjoint structure maps of the shifted spectrum are those of the spectrum, one level up. -/
theorem shift_adjoint (E : Spectrum.{u}) (n : ℕ) (x : E.space (n + 1)) :
    (shift E).adjoint n x = E.adjoint (n + 1) x :=
  rfl

/-- A spectrum is an Ω-spectrum: a homeomorphism is a homotopy equivalence. -/
def toOmegaSpectrum (E : Spectrum.{u}) : OmegaSpectrum.{u} where
  space := E.space
  base := E.base
  equiv n := (homeomorph E n).toHomotopyEquiv
  equiv_base n := adjoint_base E n

/-- The equivalences of the Ω-spectrum of a spectrum are its adjoint structure maps. -/
theorem toOmegaSpectrum_equiv_apply (E : Spectrum.{u}) (n : ℕ) (x : E.space n) :
    (toOmegaSpectrum E).equiv n x = E.adjoint n x :=
  rfl

/-- If the space `E_{n+1}` of a spectrum is a point, then so is `E_n`. -/
theorem subsingleton_of_subsingleton (E : Spectrum.{u}) (n : ℕ)
    [Subsingleton (E.space (n + 1))] : Subsingleton (E.space n) :=
  (adjoint_injective E n).subsingleton

/-- If the space `E_n` of a spectrum is discrete, then the loop space of `E_{n+1}` is
discrete. -/
theorem discreteTopology_loopSpace (E : Spectrum.{u}) (n : ℕ) [DiscreteTopology (E.space n)] :
    DiscreteTopology (Ω (E.space (n + 1)) (E.base (n + 1))) :=
  (homeomorph E n).symm.isEmbedding.discreteTopology

/-- The path components of the space `E_n` of a spectrum are the elements of the fundamental
group of `E_{n+1}` at its base point. -/
def componentsEquiv (E : Spectrum.{u}) (n : ℕ) :
    ZerothHomotopy (E.space n) ≃ FundamentalGroup (E.space (n + 1)) (E.base (n + 1)) :=
  OmegaSpectrumSanity.componentsEquiv (toOmegaSpectrum E) n

/-- A spectrum with homotopy: in the spectrification of the sphere prespectrum two points of
`E_0` lie in different path components, so that the fundamental group of `E_1` is not trivial and
the first space is not simply connected. -/
theorem exists_not_joined_base :
    ∃ E : Spectrum.{0}, (∃ x : E.space 0, ¬Joined x (E.base 0)) ∧
      Nontrivial (FundamentalGroup (E.space 1) (E.base 1)) := by
  obtain ⟨E, x, hx⟩ := FoundationalLemmas.StrictSpectrum.exists_spectrum_not_joined.{0}
  have : Nontrivial (ZerothHomotopy (E.space 0)) :=
    ⟨⟨ZerothHomotopy.mk x, ZerothHomotopy.mk (E.base 0), fun h => hx (Quotient.exact h)⟩⟩
  exact ⟨E, ⟨x, hx⟩, (componentsEquiv E 0).symm.nontrivial⟩

/-- No connectivity is part of the notion: the space of index one of a spectrum need not be path
connected. -/
theorem exists_not_joined_base_one :
    ∃ (E : Spectrum.{0}) (x : E.space 1), ¬Joined x (E.base 1) :=
  FoundationalLemmas.SpectrumHardening.exists_spectrum_one_not_joined.{0}

/-- No separation is part of the notion: there is a spectrum none of whose spaces is Hausdorff. -/
theorem exists_not_t2Space : ∃ E : Spectrum.{0}, ∀ n, ¬T2Space (E.space n) :=
  ⟨loopSet, fun _ => FoundationalLemmas.SpectrumHardening.not_t2Space_loopSet⟩

/-! ### Sequences that are not spectra -/

/-- The sequence that is constantly a two-point discrete space is not a spectrum, whatever the
base points and the structure maps. -/
theorem not_forall_space_homeomorph_bool (E : Spectrum.{0}) :
    ¬∀ n, Nonempty (E.space n ≃ₜ Bool) :=
  OmegaSpectrumSanity.not_forall_space_homeomorph_bool (toOmegaSpectrum E)

/-- The sequence that is constantly a circle is not a spectrum, whatever the base points and the
structure maps. -/
theorem not_forall_space_homeomorph_circle (E : Spectrum.{0}) :
    ¬∀ n, Nonempty (E.space n ≃ₜ Circle) :=
  OmegaSpectrumSanity.not_forall_space_homeomorph_circle (toOmegaSpectrum E)

/-- No spectrum begins with a point followed by the real line: the loop space of the line is not
a point. The sequence `{pt}, ℝ, ℝ, …` is an Ω-spectrum, the loop space of the line being
contractible, so that the homeomorphisms of a spectrum cannot be weakened to homotopy
equivalences. -/
theorem not_subsingleton_of_homeomorph_real (E : Spectrum.{0}) (e : E.space 1 ≃ₜ ℝ) :
    ¬Subsingleton (E.space 0) := by
  intro hs
  let γ : Ω (E.space 1) (E.base 1) :=
    { toFun := fun t => e.symm (e (E.base 1) + (t : ℝ) * (1 - t))
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have h : γ = Path.refl (E.base 1) :=
    (homeomorph E 0).symm.injective (Subsingleton.elim _ _)
  have h1 : γ ⟨1 / 2, by norm_num, by norm_num⟩ = E.base 1 := by
    rw [h]
    rfl
  have h2 : e (E.base 1) + (1 / 2 : ℝ) * (1 - 1 / 2) = e (E.base 1) := by
    have := congrArg e h1
    simpa [γ] using this
  norm_num at h2

end Topology.SpectrumSanity

end
