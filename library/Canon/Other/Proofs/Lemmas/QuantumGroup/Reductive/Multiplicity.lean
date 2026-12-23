import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.Character
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.Colours
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Multiplicities of colours in characters

The character of an endomorphism is a combination of the characters of the colours of at most the
level of its representation, and these are linearly independent. For an endomorphism that is
idempotent up to a scalar, the coefficient of the trivial colour counts the invariants it keeps.

## Main definitions

* `Canon.RepQFd.ColourFamily.colourCharacter`: the character of a colour.
* `Canon.RepQFd.ColourFamily.multiplicity`: the coefficient of the trivial colour.

## Main statements

* `Canon.RepQFd.ColourFamily.character_mem_span`
* `Canon.RepQFd.ColourFamily.linearIndependent_colourCharacter`
* `Canon.RepQFd.ColourFamily.finrank_range_leftComp`
-/

open scoped TensorProduct LaurentPolynomial
open CategoryTheory MonoidalCategory Finsupp

noncomputable section

namespace Canon.RepQFd

open WeightRepresentation

universe v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X} {d : ℕ}

section Extension

variable {A B : RepQFd R d}

/-- The linear map of a morphism, linearly. -/
def toLinearMapHom (V W : WeightRepresentation R
    (baseParameter (FractionRing ℤ[T;T⁻¹]) (rootVariable ^ d : ℤ[T;T⁻¹]ˣ))) :
    (V ⟶ W) →ₗ[FractionRing ℤ[T;T⁻¹]] V.space →ₗ[FractionRing ℤ[T;T⁻¹]] W.space where
  toFun f := f.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Morphisms over the field of fractions form finite-dimensional spaces. -/
theorem finiteDimensional_hom (V W : WeightRepresentation R
    (baseParameter (FractionRing ℤ[T;T⁻¹]) (rootVariable ^ d : ℤ[T;T⁻¹]ˣ))) :
    FiniteDimensional (FractionRing ℤ[T;T⁻¹]) (V ⟶ W) :=
  FiniteDimensional.of_injective (toLinearMapHom V W) fun _ _ h => hom_ext h

/-- The morphisms of a generated representation into the unit: a line at weight zero, none
otherwise. -/
theorem finrank_rep_hom_unit (hD : D.IsFiniteType) (hd : 0 < d)
    (h : (extension A).HighestVector) :
    open Classical in Module.finrank (FractionRing ℤ[T;T⁻¹]) (h.rep ⟶ extension (𝟙_ (RepQFd R d))) =
      if h.weight = 0 then 1 else 0 := by
  classical
  have := finiteDimensional_hom h.rep (extension (𝟙_ (RepQFd R d)))
  let ev : (h.rep ⟶ extension (𝟙_ (RepQFd R d))) →ₗ[FractionRing ℤ[T;T⁻¹]]
      (extension (𝟙_ (RepQFd R d))).space :=
    (LinearMap.applyₗ h.self.vec) ∘ₗ toLinearMapHom _ _
  have hev : Function.Injective ev := fun f g e => h.hom_ext_vec e
  have hle := LinearMap.finrank_le_finrank_of_injective hev
  rw [show Module.finrank (FractionRing ℤ[T;T⁻¹]) (extension (𝟙_ (RepQFd R d))).space = 1 from
    Module.finrank_baseChange.trans (Module.finrank_self _)] at hle
  split_ifs with h0
  · refine le_antisymm hle ?_
    obtain ⟨i⟩ := h.nonempty_iso hD (extension_parameter_pow_ne_one hd)
      (unitHighestVector (R := R) (d := d)) h0
    refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨i.hom ≫ unitHighestVector.generated.incl,
      fun e => ?_⟩
    have e' := congrArg Hom.toLinearMap ((congrArg (i.inv ≫ ·) e).trans Limits.comp_zero)
    simp only [Iso.inv_hom_id_assoc, zero_toLinearMap] at e'
    exact unitHighestVector.ne_zero (LinearMap.congr_fun e' unitHighestVector.self.vec)
  · refine (Module.finrank_eq_zero_iff_of_free _ _).2 ⟨fun f g => h.hom_ext_vec ?_⟩
    have hbot : ∀ y ∈ (extension (𝟙_ (RepQFd R d))).weightSpace h.weight, y = 0 := fun y hy => by
      have := (𝟙_ (RepQFd R d)).obj.mem_of_mem_baseChangeWeightSpace
        (FractionRing ℤ[T;T⁻¹]) (N := ⊥) LinearMap.id (fun x hx => by
          rw [show (𝟙_ (RepQFd R d)).obj.weightSpace h.weight = ⊥ from
            unit_weightSpace_eq_bot R _ h0, Submodule.mem_bot] at hx
          simp [hx]) hy
      simpa using this
    rw [hbot _ (f.map_mem _ _ h.self.mem), hbot _ (g.map_mem _ _ h.self.mem)]

/-- The rank of the range of precomposition does not change under extension. -/
theorem finrank_range_leftComp_extension (P : A ⟶ A) :
    Module.finrank ℤ[T;T⁻¹] (LinearMap.range (Linear.leftComp ℤ[T;T⁻¹] B P)) =
      Module.finrank (FractionRing ℤ[T;T⁻¹]) (LinearMap.range (Linear.leftComp
        (FractionRing ℤ[T;T⁻¹]) (extension B) (mapBaseChange (FractionRing ℤ[T;T⁻¹]) P.hom))) := by
  let φ : ℤ[T;T⁻¹] →+* FractionRing ℤ[T;T⁻¹] := algebraMap _ _
  let m : Module ℤ[T;T⁻¹] (extension A ⟶ extension B) :=
    Module.compHom (extension A ⟶ extension B) φ
  have : IsScalarTower ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (extension A ⟶ extension B) :=
    ⟨fun a x y => by
      change (a • x) • y = φ a • x • y
      rw [Algebra.smul_def, mul_smul]⟩
  set N := LinearMap.range (Linear.leftComp (FractionRing ℤ[T;T⁻¹]) (extension B)
    (mapBaseChange (FractionRing ℤ[T;T⁻¹]) P.hom))
  let β : LinearMap.range (Linear.leftComp ℤ[T;T⁻¹] B P) →ₗ[ℤ[T;T⁻¹]] N :=
    { toFun := fun g => ⟨mapBaseChange (FractionRing ℤ[T;T⁻¹]) g.1.hom, by
        obtain ⟨g, g', rfl⟩ := g
        exact ⟨mapBaseChange _ g'.hom, (mapBaseChange_comp _ P.hom g'.hom).symm⟩⟩
      map_add' := fun g g' => Subtype.ext (mapBaseChange_add _ g.1.hom g'.1.hom)
      map_smul' := fun c g => Subtype.ext (mapBaseChange_smul _ c g.1.hom) }
  have hβ : Function.Injective β := fun g g' e => Subtype.ext (InducedCategory.hom_ext
    (mapBaseChange_injective (congrArg Subtype.val e)))
  have : IsLocalizedModule (nonZeroDivisors ℤ[T;T⁻¹]) β :=
    { map_units := fun c => by
        have hc : φ c ≠ 0 := by simp [φ]
        rw [Module.End.isUnit_iff]
        refine ⟨fun x y e => Subtype.ext (smul_right_injective _ hc (congrArg Subtype.val e)),
          fun y => ⟨(φ c)⁻¹ • y, Subtype.ext ?_⟩⟩
        change φ c • (φ c)⁻¹ • (y : extension A ⟶ extension B) = y
        rw [smul_inv_smul₀ hc]
      surj := by
        rintro ⟨_, x, rfl⟩
        obtain ⟨c, hc, g, hg⟩ := exists_smul_eq_mapBaseChange x
        refine ⟨⟨⟨P ≫ ⟨g⟩, ⟨⟨g⟩, rfl⟩⟩, ⟨c, mem_nonZeroDivisors_of_ne_zero hc⟩⟩, Subtype.ext ?_⟩
        change φ c • (mapBaseChange _ P.hom ≫ x) = mapBaseChange _ (P.hom ≫ g)
        rw [mapBaseChange_comp, ← hg, Linear.comp_smul]
      exists_of_eq := fun {x y} e => ⟨1, by rw [hβ e]⟩ }
  rw [IsLocalization.finrank_eq (FractionRing ℤ[T;T⁻¹]) (N := N)
      (nonZeroDivisors ℤ[T;T⁻¹]) le_rfl,
    IsLocalizedModule.finrank_eq (nonZeroDivisors ℤ[T;T⁻¹]) β le_rfl]

end Extension

variable [Module.Free ℤ X] [Module.Finite ℤ X] (F : ColourFamily R d)

/-- The character of a colour: that of its endomorphism divided by the scalar. -/
def ColourFamily.colourCharacter (μ : X) : AddMonoidAlgebra (FractionRing ℤ[T;T⁻¹]) X :=
  (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (F.scalar μ))⁻¹ • character (F.proj μ)

namespace ColourFamily

variable {N : ℕ} {μ : X}

/-- A generated representation of the weight of a colour has the character of the colour. -/
theorem weightTrace_id_rep (hD : D.IsFiniteType) (hd : 0 < d) {V : RepQFd R d}
    (h : (extension V).HighestVector) (hμ : h.weight ∈ F.colours N) (ν : X) :
    weightTrace (𝟙 h.rep) ν = (F.colourCharacter h.weight).coeff ν := by
  obtain ⟨g, p, hw, hp, he⟩ := F.exists_generator hμ
  obtain ⟨i⟩ := h.nonempty_iso hD (extension_parameter_pow_ne_one hd) g hw.symm
  have hs : algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (F.scalar h.weight) ≠ 0 := by
    simpa using F.scalar_ne_zero _
  rw [← i.hom_inv_id, weightTrace_comp_comm, i.inv_hom_id, ← hp, weightTrace_comp_comm,
    colourCharacter, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_character,
    ← weightTrace_mapBaseChange, he, WeightRepresentation.weightTrace_smul, smul_eq_mul,
    inv_mul_cancel_left₀ hs]

/-- An endomorphism splits into scalars on generated representations; these give its character and
the trace of precomposition by it on the morphisms into the unit. -/
theorem exists_character_eq_sum (hD : D.IsFiniteType) (hd : 0 < d) {V : RepQFd R d}
    (P : V ⟶ V) :
    ∃ (n : ℕ) (μ : Fin n → X) (s : Fin n → FractionRing ℤ[T;T⁻¹]),
      (∀ k, μ k ∈ F.colours (level V)) ∧
      character P = ∑ k, s k • F.colourCharacter (μ k) ∧
      open Classical in LinearMap.trace (FractionRing ℤ[T;T⁻¹])
        (extension V ⟶ extension (𝟙_ (RepQFd R d)))
        (Linear.leftComp (FractionRing ℤ[T;T⁻¹]) (extension (𝟙_ (RepQFd R d)))
          (mapBaseChange (FractionRing ℤ[T;T⁻¹]) P.hom)) =
        ∑ k, if μ k = 0 then s k else 0 := by
  classical
  have hq := extension_parameter_pow_ne_one hd
  have := finiteDimensional_hom (extension V) (extension (𝟙_ (RepQFd R d)))
  set Q := mapBaseChange (FractionRing ℤ[T;T⁻¹]) P.hom
  obtain ⟨n, h, p, hsum⟩ := exists_sum_eq_id hD hq (extension V)
  choose s hs using fun k => (h k).exists_smul_id_eq hD ((h k).generated.incl ≫ Q ≫ p k)
  have hQ : Q = ∑ k, (Q ≫ p k) ≫ (h k).generated.incl := by
    simp only [Category.assoc, ← Preadditive.comp_sum, hsum, Category.comp_id]
  refine ⟨n, fun k => (h k).weight, s, fun k => F.weight_mem V (h k), ?_, ?_⟩
  · refine AddMonoidAlgebra.ext (Finsupp.ext fun ν => ?_)
    rw [coeff_character, ← weightTrace_mapBaseChange, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply]
    let tr : (extension V ⟶ extension V) →+ FractionRing ℤ[T;T⁻¹] :=
      { toFun := fun f => weightTrace f ν
        map_zero' := by simp [weightTrace, zero_toLinearMap]
        map_add' := fun f g => by simp [weightTrace, add_toLinearMap, mul_add] }
    change tr Q = _
    rw [hQ, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change weightTrace _ ν = _
    rw [weightTrace_comp_comm, ← hs k, WeightRepresentation.weightTrace_smul,
      F.weightTrace_id_rep hD hd (h k) (F.weight_mem V (h k)) ν, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, smul_eq_mul]
  · have hT : Linear.leftComp (FractionRing ℤ[T;T⁻¹]) (extension (𝟙_ (RepQFd R d))) Q =
        ∑ k, Linear.leftComp (FractionRing ℤ[T;T⁻¹]) (extension (𝟙_ (RepQFd R d))) (Q ≫ p k) ∘ₗ
          Linear.leftComp (FractionRing ℤ[T;T⁻¹]) (extension (𝟙_ (RepQFd R d)))
            (h k).generated.incl := by
      refine LinearMap.ext fun f => ?_
      rw [LinearMap.sum_apply]
      conv_lhs => rw [hQ]
      change (∑ k, (Q ≫ p k) ≫ (h k).generated.incl) ≫ f = _
      rw [Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun k _ => Category.assoc _ _ _
    rw [hT, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := finiteDimensional_hom (h k).rep (extension (𝟙_ (RepQFd R d)))
    rw [LinearMap.trace_comp_comm']
    have e : Linear.leftComp (FractionRing ℤ[T;T⁻¹]) (extension (𝟙_ (RepQFd R d)))
          (h k).generated.incl ∘ₗ
        Linear.leftComp (FractionRing ℤ[T;T⁻¹]) (extension (𝟙_ (RepQFd R d))) (Q ≫ p k) =
          s k • LinearMap.id := LinearMap.ext fun f => by
      change (h k).generated.incl ≫ (Q ≫ p k) ≫ f = s k • f
      rw [← Category.assoc, ← hs k, Linear.smul_comp, Category.id_comp]
    rw [e, map_smul, LinearMap.trace_id, finrank_rep_hom_unit hD hd, smul_eq_mul]
    split_ifs <;> simp

/-- Characters are combinations of the colours of at most the level. -/
theorem character_mem_span (hD : D.IsFiniteType) (hd : 0 < d) {V : RepQFd R d} (P : V ⟶ V) :
    character P ∈ Submodule.span (FractionRing ℤ[T;T⁻¹])
      (F.colourCharacter '' (F.colours (level V) : Set X)) := by
  obtain ⟨n, μ, s, hμ, e, -⟩ := F.exists_character_eq_sum hD hd P
  rw [e]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ k, hμ k, rfl⟩)

theorem coeff_colourCharacter (hμ : μ ∈ F.colours N) :
    ∃ n : X → ℕ, n μ = 1 ∧ (∀ ν, n ν ≠ 0 → ∃ η : I →₀ ℤ, 0 ≤ η ∧ ν = μ - R.rootHom η) ∧
      ∀ ν, (F.colourCharacter μ).coeff ν = n ν := by
  obtain ⟨w₀, hc⟩ := F.exists_isColour hμ
  obtain ⟨n, h1, h2, h3⟩ := hc.exists_weight_traces
  refine ⟨n, h1, h2, fun ν => ?_⟩
  have hs : algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (F.scalar μ) ≠ 0 := by
    simpa using F.scalar_ne_zero _
  rw [colourCharacter, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_character,
    weightTrace, h3, map_mul, map_natCast, smul_eq_mul, inv_mul_cancel_left₀ hs]

/-- The characters of the colours are linearly independent. -/
theorem linearIndependent_colourCharacter (hD : D.IsFiniteType) :
    LinearIndependent (FractionRing ℤ[T;T⁻¹])
      fun μ : {μ : X // ∃ N, μ ∈ F.colours N} => F.colourCharacter μ.1 := by
  classical
  obtain ⟨f, M, hM, hf⟩ := R.exists_root_functional hD 1
  have hpos : ∀ η : I →₀ ℤ, 0 ≤ η → η ≠ 0 → 0 < f (R.rootHom η) := by
    intro η h0 hne
    rw [RootDatum.rootHom, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    simp only [map_smul, hf]
    refine Finset.sum_pos (fun i hi => ?_) (Finsupp.support_nonempty_iff.2 hne)
    have h₁ : 0 < η i := lt_of_le_of_ne (h0 i) (Finsupp.mem_support_iff.1 hi).symm
    have h₂ := D.d_pos i
    rw [smul_eq_mul]
    positivity
  refine linearIndependent_iff'.2 fun s c hsum => ?_
  by_contra! hex
  obtain ⟨a, hamax⟩ := (s.filter fun a => c a ≠ 0).exists_max_image (fun a => f a.1)
    (let ⟨a, ha, ha'⟩ := hex; ⟨a, Finset.mem_filter.2 ⟨ha, ha'⟩⟩)
  obtain ⟨ha, hca⟩ := Finset.mem_filter.1 hamax.1
  have e := congrArg (fun x : AddMonoidAlgebra (FractionRing ℤ[T;T⁻¹]) X => x.coeff a.1) hsum
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, smul_eq_mul] at e
  rw [Finset.sum_eq_single a ?_ (fun h => absurd ha h)] at e
  · obtain ⟨n, h1, -, h3⟩ := F.coeff_colourCharacter a.2.choose_spec
    rw [h3, h1, Nat.cast_one, mul_one] at e
    exact hca e
  · intro b hb hba
    by_contra hne
    obtain ⟨hcb, hcoeff⟩ := mul_ne_zero_iff.1 hne
    obtain ⟨n, -, h2, h3⟩ := F.coeff_colourCharacter b.2.choose_spec
    rw [h3, Nat.cast_ne_zero] at hcoeff
    obtain ⟨η, h0, hη⟩ := h2 _ hcoeff
    have hη0 : η ≠ 0 := fun h => hba (Subtype.ext (by rw [hη, h, map_zero, sub_zero]))
    have hle := hamax.2 b (Finset.mem_filter.2 ⟨hb, hcb⟩)
    rw [hη, map_sub] at hle
    linarith [hpos η h0 hη0]

/-- The coefficient of the trivial colour, on the span of the characters of all colours. -/
theorem exists_multiplicity (hD : D.IsFiniteType) :
    ∃ ε : AddMonoidAlgebra (FractionRing ℤ[T;T⁻¹]) X →ₗ[FractionRing ℤ[T;T⁻¹]]
        FractionRing ℤ[T;T⁻¹],
      open Classical in
      ∀ {N : ℕ} {μ : X}, μ ∈ F.colours N → ε (F.colourCharacter μ) = if μ = 0 then 1 else 0 := by
  classical
  have hli := F.linearIndependent_colourCharacter hD
  obtain ⟨g, hg⟩ := (Finsupp.linearCombination (FractionRing ℤ[T;T⁻¹])
    fun μ : {μ : X // ∃ N, μ ∈ F.colours N} => F.colourCharacter
      μ.1).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 hli)
  refine ⟨Finsupp.lapply ⟨0, 0, F.zero_mem 0⟩ ∘ₗ g, fun {N μ} hμ => ?_⟩
  have e := LinearMap.congr_fun hg (single ⟨μ, N, hμ⟩ 1)
  rw [LinearMap.comp_apply, linearCombination_single, one_smul, LinearMap.id_apply] at e
  rw [LinearMap.comp_apply, e, Finsupp.lapply_apply, Finsupp.single_apply]
  simp only [Subtype.mk.injEq]

/-- The coefficient of the trivial colour. -/
def multiplicity (hD : D.IsFiniteType) :
    AddMonoidAlgebra (FractionRing ℤ[T;T⁻¹]) X →ₗ[FractionRing ℤ[T;T⁻¹]]
      FractionRing ℤ[T;T⁻¹] :=
  (F.exists_multiplicity hD).choose

open Classical in
theorem multiplicity_colourCharacter (hD : D.IsFiniteType) (hμ : μ ∈ F.colours N) :
    F.multiplicity hD (F.colourCharacter μ) = if μ = 0 then 1 else 0 :=
  (F.exists_multiplicity hD).choose_spec hμ

/-- An endomorphism idempotent up to a scalar keeps as many invariants as the trivial colour
occurs in its character. -/
theorem finrank_range_leftComp (hD : D.IsFiniteType) (hd : 0 < d) {V : RepQFd R d} {P : V ⟶ V}
    {r : ℤ[T;T⁻¹]} (hr : r ≠ 0) (hP : P ≫ P = r • P) :
    (Module.finrank ℤ[T;T⁻¹] (LinearMap.range (Linear.leftComp ℤ[T;T⁻¹] (𝟙_ (RepQFd R d)) P)) :
        FractionRing ℤ[T;T⁻¹]) =
      (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) r)⁻¹ * F.multiplicity hD (character P) := by
  classical
  obtain ⟨n, μ, s, hμ, e, htr⟩ := F.exists_character_eq_sum hD hd P
  have hε : F.multiplicity hD (character P) = ∑ k, if μ k = 0 then s k else 0 := by
    rw [e, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, F.multiplicity_colourCharacter hD (hμ k)]
    split_ifs <;> simp
  rw [hε, ← htr, finrank_range_leftComp_extension]
  have := finiteDimensional_hom (extension V) (extension (𝟙_ (RepQFd R d)))
  set L := Linear.leftComp (FractionRing ℤ[T;T⁻¹]) (extension (𝟙_ (RepQFd R d)))
    (mapBaseChange (FractionRing ℤ[T;T⁻¹]) P.hom)
  set a := algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) r
  have ha : a ≠ 0 := by simpa [a] using hr
  have hL : ∀ f, L (L f) = a • L f := fun f => by
    change mapBaseChange _ P.hom ≫ mapBaseChange _ P.hom ≫ f = a • (mapBaseChange _ P.hom ≫ f)
    rw [← Category.assoc, ← mapBaseChange_comp, ← Linear.smul_comp, ← mapBaseChange_smul]
    exact congrArg (fun g : V ⟶ V => mapBaseChange _ g.hom ≫ f) hP
  have hproj : LinearMap.IsProj (LinearMap.range L) (a⁻¹ • L) := by
    refine ⟨fun f => Submodule.smul_mem _ _ (LinearMap.mem_range_self L f), ?_⟩
    rintro _ ⟨f, rfl⟩
    rw [LinearMap.smul_apply, hL, smul_smul, inv_mul_cancel₀ ha, one_smul]
  rw [← trace_of_isProj hproj, map_smul, smul_eq_mul]

end ColourFamily

end Canon.RepQFd

end
