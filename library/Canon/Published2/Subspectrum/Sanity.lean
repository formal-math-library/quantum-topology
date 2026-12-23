/-
Tests for subspectra of sequential spectra.
-/
import Canon.Published2.Subspectrum
import Canon.Lemmas.StableHomotopy.Sphere

/-!
# Tests for `Published2.Subspectrum`

* Maps of spectra into a subspectrum are the maps into the spectrum with values in the subsets, and
  the inclusion is a map of spectra.  Restriction is compatible with identities and composition.
* The base points form a subspectrum, and so do the images of a map of spectra; the part of a
  spectrum from some level on is a subspectrum.
* The sphere spectrum is the only subspectrum of itself that contains all of `S⁰`.  So there is no
  subspectrum with all of `S⁰` in level `0` and only the base point in level `1`.
-/

namespace Published2.SubspectrumSanity

open CategoryTheory SequentialSpectrum

universe u

section General

variable {X Y Z : SequentialSpectrum.{u}} (A : Subspectrum X) (B : Subspectrum Y)
  (C : Subspectrum Z)

/-- The inclusion of a subspectrum is a map of spectra. -/
theorem exists_inclusion : ∃ i : A.spectrum ⟶ X, ∀ n x, Hom.app i n x = x.1 :=
  ⟨⟨fun _ => ⟨Subtype.val, continuous_subtype_val⟩, fun _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩

/-- **Maps into a subspectrum** are the maps into the spectrum with values in the subsets. -/
theorem existsUnique_hom (f : Z ⟶ X) (h : ∀ n z, Hom.app f n z ∈ A.carrier n) :
    ∃! g : Z ⟶ A.spectrum, ∀ n z, (Hom.app g n z).1 = Hom.app f n z := by
  refine ⟨⟨fun n => ⟨fun z => ⟨Hom.app f n z, h n z⟩, (Hom.app f n).continuous.subtype_mk _⟩,
    fun n => Subtype.ext (f.app_base n), fun n t z => Subtype.ext (f.app_structMap n t z)⟩,
    fun _ _ => rfl, fun g hg => ?_⟩
  exact hom_ext fun n z => Subtype.ext (hg n z)

/-- The restriction of a map has the values of the map. -/
theorem restrict_apply (f : X ⟶ Y) (h : ∀ n, Set.MapsTo (Hom.app f n) (A.carrier n) (B.carrier n))
    (n : ℕ) (x : A.spectrum.space n) :
    (Hom.app (Subspectrum.restrict f A B h) n x).1 = Hom.app f n x.1 := rfl

/-- The restriction of the identity is the identity. -/
theorem restrict_id :
    Subspectrum.restrict (𝟙 X) A A (fun _ => Set.mapsTo_id _) = 𝟙 A.spectrum := rfl

/-- The restriction of a composite is the composite of the restrictions. -/
theorem restrict_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : ∀ n, Set.MapsTo (Hom.app f n) (A.carrier n) (B.carrier n))
    (hg : ∀ n, Set.MapsTo (Hom.app g n) (B.carrier n) (C.carrier n)) :
    Subspectrum.restrict (f ≫ g) A C (fun n => (hg n).comp (hf n)) =
      Subspectrum.restrict f A B hf ≫ Subspectrum.restrict g B C hg := rfl

/-- The base points form a subspectrum. -/
theorem exists_carrier_eq_base (X : SequentialSpectrum.{u}) :
    ∃ A : Subspectrum X, ∀ n, A.carrier n = {X.base n} :=
  ⟨⟨fun n => {X.base n}, fun _ => rfl, fun n t _ h => h ▸ X.structMap_base n t⟩, fun _ => rfl⟩

/-- The images of a map of spectra form a subspectrum. -/
theorem exists_carrier_eq_range (f : Z ⟶ X) :
    ∃ A : Subspectrum X, ∀ n, A.carrier n = Set.range (Hom.app f n) := by
  refine ⟨⟨fun n => Set.range (Hom.app f n), fun n => ⟨_, f.app_base n⟩, ?_⟩, fun _ => rfl⟩
  rintro n t _ ⟨z, rfl⟩
  exact ⟨_, f.app_structMap n t z⟩

/-- The part of a spectrum from the level `p` on, with base points in the lower levels, is a
subspectrum. -/
theorem exists_spectrum_eq_truncation (X : SequentialSpectrum.{u}) (p : ℕ) :
    ∃ A : Subspectrum X, A.spectrum = X.truncation p := by
  refine ⟨⟨fun n => {x | p ≤ n ∨ x = X.base n}, fun _ => .inr rfl, ?_⟩, rfl⟩
  rintro n t x (h | rfl)
  exacts [.inl (Nat.le_succ_of_le h), .inr (X.structMap_base n t)]

end General

section Examples

/-- **A subspectrum of the sphere spectrum that contains `S⁰` is the sphere spectrum.** -/
theorem carrier_eq_univ (A : Subspectrum sphereSpectrum.{u}) (h : A.carrier 0 = Set.univ) (n : ℕ) :
    A.carrier n = Set.univ := by
  induction n with
  | zero => exact h
  | succ n ih =>
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨u, z, rfl⟩ := SmashSphere.exists_mk_eq x
    have h1 := A.structMap_mem n (u 0) (SmashSphere.mk (Fin.tail u) z) (ih ▸ Set.mem_univ _)
    rw [← Fin.cons_self_tail u]
    exact h1

/-- There is no subspectrum of the sphere spectrum with all of `S⁰` in level `0` and only the base
point in level `1`. -/
theorem not_exists_subspectrum : ¬ ∃ A : Subspectrum sphereSpectrum.{u},
    A.carrier 0 = Set.univ ∧ A.carrier 1 = {sphereSpectrum.base 1} := by
  rintro ⟨A, h0, h1⟩
  have h2 : ∀ x : sphereSpectrum.{u}.space 1, x = sphereSpectrum.base 1 := fun x =>
    h1.subset (carrier_eq_univ A h0 1 ▸ Set.mem_univ x)
  exact sphereFundamentalLoops.loop_not_homotopic_const one_pos
    ((GenLoop.ext _ _ fun t => h2 _ : sphereFundamentalLoops.{u}.loop 1 = GenLoop.const) ▸ .refl _)

end Examples

end Published2.SubspectrumSanity
