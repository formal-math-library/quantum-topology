/-
Tests for relative modular categories.
-/
import Canon.RelativeModular
import Canon.RelativeModular.SmallSet.Sanity
import Canon.RelativeModular.Witnesses.GenericProjective
import Canon.Lemmas.FurtherNotions.KirbyColour
import Canon.Lemmas.RelativeModular.Pointed
import Canon.Lemmas.QuantumGroup.UnrolledSigma
import Canon.Lemmas.QuantumGroup.UnrolledPairing
import Canon.Lemmas.QuantumGroup.UnrolledDecomposition
import Canon.Lemmas.QuantumGroup.UnrolledRepresentatives
import Canon.Lemmas.RelativeModular.UnrolledTrace
import Canon.Lemmas.RelativeModular.ShiftedLine
import Canon.Lemmas.RelativeModular.CyclicThree

/-!
# Tests for `RelativeModular.IsDeRenziRelativeModular`

* General properties: there are generic degrees; the objects `σ t` are simple, pairwise
  non-isomorphic, and `σ 0` is the unit object up to isomorphism; a simple object has one degree
  only; the simple objects of generic degree are projective; every ideal that holds one of them
  contains all projective objects; every generic degree has a simple object, and the scalars `Δ₊`
  and `Δ₋` of its Kirby colour are not zero.
* A criterion for the pointed category of a bicharacter, with the quadratic form as twist.
* Examples: the toric code, a modular category, for trivial groups; the toric code graded by
  the magnetic charge, with the electric charge as periodicity group; the lines indexed by the
  integers, with `0` as only non-generic degree.
* The example of the source: the weight modules of the unrolled quantum group of `sl(2)` at a
  root of unity, whose simple projective objects `V_α` have dimension `r` and modified dimensions
  `d(α)` that vary with `α`; the first identity of the Kirby colours there, with the constant
  `r² r'` divided by `d(α)`.
* Non-examples: sets of degrees that are everything, or half of everything; a family of degrees
  that is not additive; a symmetric category with two simple objects; realisations that are
  constant, fermionic, of non-zero degree, or braided non-trivially within a degree; generic degrees
  none of which has an object, or one of which has an object and one has none; a Kirby colour of
  dimension zero; an object that is not a sum of homogeneous ones; a generic degree that is not
  semisimple.
-/

namespace RelativeModular

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.Pointed

open scoped Pointwise

universe w₂ w₁ w v u

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {G : Type w₁} [AddCommGroup G] {Z : Type w₂} [AddCommGroup Z]
  {θ : 𝟭 C ≅ 𝟭 C} {𝒞 : G → ObjectProperty C} {X : Set G} {σ : Z → C}

/-- A relative modular category has generic degrees: the set `X` is not everything. -/
theorem IsDeRenziRelativeModular.exists_notMem (h : IsDeRenziRelativeModular k θ 𝒞 X σ) :
    ∃ g, g ∉ X :=
  exists_notMem_of_isSmallSymmetric h.small

/-- The object `σ 0` is isomorphic to the unit object. -/
theorem IsDeRenziRelativeModular.nonempty_unit_iso (h : IsDeRenziRelativeModular k θ 𝒞 X σ) :
    Nonempty (𝟙_ C ≅ σ 0) := by
  obtain ⟨m⟩ := h.monoidal
  exact ⟨Functor.Monoidal.εIso (Discrete.functor σ)⟩

/-- The object `σ (s + t)` is isomorphic to `σ s ⊗ σ t`. -/
theorem IsDeRenziRelativeModular.nonempty_tensor_iso (h : IsDeRenziRelativeModular k θ 𝒞 X σ)
    (s t : Z) : Nonempty (σ s ⊗ σ t ≅ σ (s + t)) := by
  obtain ⟨m⟩ := h.monoidal
  exact ⟨Functor.Monoidal.μIso (Discrete.functor σ) ⟨s⟩ ⟨t⟩⟩

/-- A simple object has at most one degree. -/
theorem IsDeRenziRelativeModular.degree_unique (h : IsDeRenziRelativeModular k θ 𝒞 X σ)
    {g g' : G} {V : C} (hV : ModifiedTrace.IsSimple k V) (hg : 𝒞 g V) (hg' : 𝒞 g' V) : g = g' := by
  by_contra hne
  have h0 : 𝟙 V = 0 := h.grading.eq_zero_of_ne hg hg' hne (𝟙 V)
  have h1 : (1 : k) = 0 := hV.1 (by simp [h0])
  exact one_ne_zero h1

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] in
/-- An object isomorphic to a simple object is simple. -/
theorem isSimple_of_iso {V W : C} (e : V ≅ W) (hV : ModifiedTrace.IsSimple k V) :
    ModifiedTrace.IsSimple k W := by
  constructor
  · intro a c hac
    refine hV.1 ?_
    have h1 := congrArg (fun f => e.hom ≫ f ≫ e.inv) hac
    simpa using h1
  · intro f
    obtain ⟨a, ha⟩ := hV.2 (e.hom ≫ f ≫ e.inv)
    refine ⟨a, ?_⟩
    have h1 := congrArg (fun f => e.inv ≫ f ≫ e.hom) ha
    simpa using h1

/-- The objects `σ t` of a relative modular category are simple. -/
theorem IsDeRenziRelativeModular.sigma_isSimple (h : IsDeRenziRelativeModular k θ 𝒞 X σ) (t : Z) :
    ModifiedTrace.IsSimple k (σ t) := by
  by_cases ht : t = 0
  · obtain ⟨e⟩ := h.nonempty_unit_iso
    rw [ht]
    exact isSimple_of_iso e h.unit_simple
  · exact isSimple_of_iso (ρ_ (σ t)) (h.sigma_free t ht (𝟙_ C) h.unit_simple).1

/-- The realisation is injective on isomorphism classes: isomorphic objects `σ s` and `σ t` have
`s = t`. -/
theorem IsDeRenziRelativeModular.eq_of_sigma_iso (h : IsDeRenziRelativeModular k θ 𝒞 X σ) {s t : Z}
    (e : σ s ≅ σ t) : s = t := by
  by_contra hne
  have hst : s - t ≠ 0 := sub_ne_zero.2 hne
  obtain ⟨e'⟩ := h.nonempty_tensor_iso (s - t) t
  rw [sub_add_cancel] at e'
  exact (h.sigma_free (s - t) hst (σ t) (h.sigma_isSimple t)).2.false (e' ≪≫ e)

/-- The simple objects of a generic degree are projective. -/
theorem IsDeRenziRelativeModular.projective_of_isSimple (h : IsDeRenziRelativeModular k θ 𝒞 X σ)
    {g : G} (hg : g ∉ X) {V : C} (hV : 𝒞 g V) (hs : ModifiedTrace.IsSimple k V) : Projective V := by
  obtain ⟨t, n, S, hS, ζ, ht, -, -, h1, -, -⟩ := h.exists_trace
  obtain ⟨i, ⟨z, ⟨e⟩⟩, -⟩ := (h1 g hg).2 V hV hs
  have hp : Projective (σ z ⊗ S g i) := (ht.2.1.2 (S g i) (σ z) (hS g i)).2
  exact Projective.of_iso e.symm hp

/-- The ideal of the trace is no further choice: every ideal that holds a simple object of generic
degree contains the projective objects, so that a trace on it restricts to a trace on them. -/
theorem IsDeRenziRelativeModular.mem_of_projective (h : IsDeRenziRelativeModular k θ 𝒞 X σ)
    {A : ObjectProperty C} (hA : ModifiedTrace.IsIdeal A) {g : G} (hg : g ∉ X) {V : C}
    (hV : 𝒞 g V) (hs : ModifiedTrace.IsSimple k V) (hm : A V) {P : C} (hP : Projective P) :
    A P := by
  obtain ⟨t, n, S, hS, ζ, ht, -, -, h1, -, -⟩ := h.exists_trace
  obtain ⟨i, ⟨z, ⟨e⟩⟩, -⟩ := (h1 g hg).2 V hV hs
  obtain ⟨e0⟩ := h.nonempty_unit_iso
  obtain ⟨e1⟩ := h.nonempty_tensor_iso (-z) z
  rw [neg_add_cancel] at e1
  have := hA.1
  -- the representative `S g i` of the orbit of `V` is `σ (-z) ⊗ V`
  have hi : A (S g i) := A.prop_of_retract
    (((λ_ (S g i)).symm ≪≫ whiskerRightIso (e0 ≪≫ e1.symm) (S g i) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (σ (-z)) e.symm).retract) (hA.2 V (σ (-z)) hm).2
  exact RelativeModular.mem_of_projective hA hi ((h1 g hg).1 i).2.2.1 hP

/-- Every generic degree has a simple object. -/
theorem IsDeRenziRelativeModular.exists_isSimple (h : IsDeRenziRelativeModular k θ 𝒞 X σ)
    {g : G} (hg : g ∉ X) : ∃ V : C, 𝒞 g V ∧ ModifiedTrace.IsSimple k V := by
  obtain ⟨g₀, hg₀, V₀, hV₀, hs₀⟩ := h.exists_generic_isSimple
  exact FurtherNotions.KirbyColour.exists_isSimple h hg₀ hg hV₀ hs₀

/-- The stabilisation scalars of a relative modular category are not zero, as Costantino, Geer and
Patureau-Mirand require: for every generic degree `g`, a trace `t` on the projective objects and
representatives `S l` of the orbits of simple objects of degree `g`, the circle with framing `1` and
linking number `-1` coloured by the Kirby colour `∑ d(S l) S l` does not act as zero on all the
`S i`, so that `Δ₊ ≠ 0`, and neither does the circle with framing `-1` and linking number `1`, so
that `Δ₋ ≠ 0`. -/
theorem IsDeRenziRelativeModular.exists_stabilisation_ne_zero
    (h : IsDeRenziRelativeModular k θ 𝒞 X σ) {g : G} (hg : g ∉ X) :
    ∃ (t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k) (n : ℕ)
      (S : Fin n → C) (hS : ∀ l, isProjective C (S l)),
      ModifiedTrace.IsRightTrace θ (isProjective C) t ∧
      (∀ l, 𝒞 g (S l) ∧ ModifiedTrace.IsSimple k (S l)) ∧
      (∀ V : C, 𝒞 g V → ModifiedTrace.IsSimple k V → ∃! l, ∃ z : Z, Nonempty (V ≅ σ z ⊗ S l)) ∧
      (∃ i, ∑ l, t ⟨S l, hS l⟩ (𝟙 (S l)) • ModifiedTrace.rightPartialTrace θ (S l)
        ((β_ (S l) (S i)).inv ≫ (β_ (S i) (S l)).inv ≫ S i ◁ θ.hom.app (S l)) ≠ 0) ∧
      ∃ i, ∑ l, t ⟨S l, hS l⟩ (𝟙 (S l)) • ModifiedTrace.rightPartialTrace θ (S l)
        ((β_ (S i) (S l)).hom ≫ (β_ (S l) (S i)).hom ≫ S i ◁ θ.inv.app (S l)) ≠ 0 := by
  obtain ⟨g₀, hg₀, V₀, hV₀, hs₀⟩ := h.exists_generic_isSimple
  exact FurtherNotions.KirbyColour.exists_stabilisation_ne_zero h hg₀ hg hV₀ hs₀

end General

section Pointed

/-! ### Pointed categories -/

/-- A criterion for the pointed category of a bicharacter `b` on `A`, with its quadratic form as
twist, graded through an additive map `π : A → G`, with the objects of the degrees `ι z` for an
injective additive map `ι : Z → A`: it is relative modular when `π ∘ ι = 0`, the quadratic form
vanishes on the image of `ι`, the double braiding with `ι z` is given by a pairing `ψ` of `G`
and `Z`, the degrees `s g i` represent the orbits of `ι Z` in the fibre of `π` over each generic
`g`, every generic fibre has `ζ ≠ 0` orbits, and the sums of the double braidings
`b(x, y) b(y, x)` of the differences `x = s g i - s g j`, `i ≠ j`, with the representatives
`y = s h l` of a generic fibre vanish. -/
theorem isRelativeModular_pointed {A k : Type} [AddCommGroup A] [Field k] (b : Bicharacter A k)
    {G : Type w₁} [AddCommGroup G] {Z : Type w₂} [AddCommGroup Z] (π : A →+ G) (ι : Z →+ A)
    {X : Set G} (hX : IsSmallSymmetric X) (hι : Function.Injective ι) (hπι : ∀ z, π (ι z) = 0)
    (hq : ∀ z, b.toFun (ι z) (ι z) = 1) (ψ : G → Z → kˣ)
    (hψ₁ : ∀ g h t, ψ (g + h) t = ψ g t * ψ h t) (hψ₂ : ∀ g s t, ψ g (s + t) = ψ g s * ψ g t)
    (hψ : ∀ x z, b.toFun x (ι z) * b.toFun (ι z) x = ψ (π x) z) (n : G → ℕ)
    (s : ∀ g, Fin (n g) → A) (ζ : k) (hζ : ζ ≠ 0) (hs : ∀ g, g ∉ X → ∀ i, π (s g i) = g)
    (hs' : ∀ g, g ∉ X → ∀ x, π x = g → ∃! i, ∃ z, x = ι z + s g i)
    (hn : ∀ h, h ∉ X → (n h : k) = ζ)
    (hmod : ∀ g h, g ∉ X → h ∉ X → ∀ i j, i ≠ j →
      ∑ l, ((b.toFun (s g i - s g j) (s h l) * b.toFun (s h l) (s g i - s g j) : kˣ) : k) = 0) :
    IsDeRenziRelativeModular k (quadraticTwist b) (fun (g : G) (x : Pointed b) => π x.deg = g) X
      (fun z : Z => (⟨ι z⟩ : Pointed b)) where
  small := hX
  grading := isGrading_degree b π
  ribbon := isRibbon_quadraticTwist b
  unit_simple := isSimple _
  exists_decomposition := exists_decomposition_model b π
  monoidal := nonempty_monoidal_discrete ι
  sigma_mem := hπι
  sigma_twist := fun t => quadraticTwist_hom_app_eq_id (hq t)
  sigma_free := fun t ht V _ => sigma_free_model b ι hι t ht V
  exists_pairing := exists_pairing_model b π ι ψ hψ₁ hψ₂ hψ
  generic_semisimple := fun g _ => generic_semisimple_model b π g
  exists_generic_isSimple := by
    obtain ⟨g, hg⟩ := exists_notMem_of_isSmallSymmetric hX
    have h0 : n g ≠ 0 := fun h0 => hζ (by rw [← hn g hg, h0, Nat.cast_zero])
    exact ⟨g, hg, ⟨s g ⟨0, Nat.pos_of_ne_zero h0⟩⟩, hs g hg _, isSimple _⟩
  exists_trace := exists_trace_model b π ι X n s ζ hζ hs hs' hn hmod

/-- The toric code, the pointed category of the bicharacter `(-1)^(x₁ y₂)` on `ℤ/2 × ℤ/2` over
the rationals, is a modular category: it is relative modular for the trivial grading group, the
trivial periodicity group and the empty set of degrees, with its four simple objects as
representatives and modularity parameter `4`. -/
theorem isRelativeModular_toric :
    IsDeRenziRelativeModular ℚ (quadraticTwist (toricBicharacter ℚ))
      (fun (g : Unit) (x : Pointed (toricBicharacter ℚ)) =>
        (0 : ZMod 2 × ZMod 2 →+ Unit) x.deg = g) ∅
      (fun z : Unit => (⟨(0 : Unit →+ ZMod 2 × ZMod 2) z⟩ : Pointed (toricBicharacter ℚ))) := by
  refine isRelativeModular_pointed (toricBicharacter ℚ) 0 0 Example.isSmallSymmetric_empty
    (fun a c _ => Subsingleton.elim a c) (fun _ => rfl) (fun z => ?_) (fun _ _ => 1)
    (fun _ _ _ => (one_mul 1).symm) (fun _ _ _ => (one_mul 1).symm) (fun x z => ?_) (fun _ => 4)
    (fun _ => ![(0, 0), (0, 1), (1, 0), (1, 1)]) 4 (by norm_num) (fun _ _ _ => rfl)
    (fun g hg x hx => ?_) (fun _ _ => by norm_num) (fun g h _ _ i j hij => ?_)
  · rw [AddMonoidHom.zero_apply, Bicharacter.zero_left]
  · rw [AddMonoidHom.zero_apply, Bicharacter.zero_left, Bicharacter.zero_right, one_mul]
  · clear hx hg
    unfold ExistsUnique
    revert x
    decide
  · have h1 : ∀ i j : Fin 4, i ≠ j → ∑ l : Fin 4,
        ((toricSign ((![(0, 0), (0, 1), (1, 0), (1, 1)] : Fin 4 → ZMod 2 × ZMod 2) i -
            ![(0, 0), (0, 1), (1, 0), (1, 1)] j) (![(0, 0), (0, 1), (1, 0), (1, 1)] l) : ℤ) *
          (toricSign (![(0, 0), (0, 1), (1, 0), (1, 1)] l)
            ((![(0, 0), (0, 1), (1, 0), (1, 1)] : Fin 4 → ZMod 2 × ZMod 2) i -
              ![(0, 0), (0, 1), (1, 0), (1, 1)] j) : ℤ)) = 0 := by
      decide
    simp only [toricBicharacter, Units.val_mul, Bicharacter.ofSign_toFun]
    exact_mod_cast h1 i j hij

/-- The toric code graded by the magnetic charge `x₂ ∈ ℤ/2`, with the powers of the electric
charge `(1, 0)` as the objects `σ z`, `z ∈ ℤ/2`: it is relative modular, with the pairing
`(g, z) ↦ (-1)^(g z)`, one orbit of simple objects in each degree and modularity parameter
`1`. -/
theorem isRelativeModular_toric_snd :
    IsDeRenziRelativeModular ℚ (quadraticTwist (toricBicharacter ℚ))
      (fun (g : ZMod 2) (x : Pointed (toricBicharacter ℚ)) =>
        AddMonoidHom.snd (ZMod 2) (ZMod 2) x.deg = g) ∅
      (fun z : ZMod 2 =>
        (⟨AddMonoidHom.inl (ZMod 2) (ZMod 2) z⟩ : Pointed (toricBicharacter ℚ))) := by
  refine isRelativeModular_pointed (toricBicharacter ℚ) (AddMonoidHom.snd _ _)
    (AddMonoidHom.inl _ _) Example.isSmallSymmetric_empty (fun a c hac => (Prod.ext_iff.1 hac).1)
    (fun _ => rfl) (fun z => ?_) (parityBicharacter ℚ).toFun (parityBicharacter ℚ).map_add_left
    (parityBicharacter ℚ).map_add_right (fun x z => ?_) (fun _ => 1) (fun g _ => (0, g)) 1
    one_ne_zero (fun _ _ _ => rfl) (fun g hg x hx => ?_) (fun _ _ => Nat.cast_one)
    (fun g h _ _ i j hij => absurd (Subsingleton.elim i j) hij)
  · have h1 : toricSign (AddMonoidHom.inl (ZMod 2) (ZMod 2) z)
        (AddMonoidHom.inl (ZMod 2) (ZMod 2) z) = 1 := by
      revert z
      decide
    change Units.map _ (toricSign _ _) = 1
    rw [h1, map_one]
  · have h1 : toricSign x (AddMonoidHom.inl (ZMod 2) (ZMod 2) z) *
        toricSign (AddMonoidHom.inl (ZMod 2) (ZMod 2) z) x =
        paritySign (AddMonoidHom.snd (ZMod 2) (ZMod 2) x) z := by
      revert x z
      decide
    change Units.map _ (toricSign _ _) * Units.map _ (toricSign _ _) =
      Units.map _ (paritySign _ _)
    rw [← map_mul, h1]
  · clear hg
    subst hx
    refine ⟨0, ?_, fun i _ => Subsingleton.elim i 0⟩
    revert x
    decide

/-- The set `{0}` of integers is small and symmetric. -/
theorem isSmallSymmetric_singleton_zero : IsSmallSymmetric ({0} : Set ℤ) :=
  isSmallSymmetric_of_finite (by simp) (Set.finite_singleton 0)

/-- The lines indexed by the integers with the trivial braiding, graded by their index, are
relative modular for the trivial periodicity group and the set `{0}` of non-generic degrees:
every degree other than `0` has one simple object, and the modularity parameter is `1`. -/
theorem isRelativeModular_int :
    IsDeRenziRelativeModular ℚ (quadraticTwist (trivialBicharacter ℚ ℤ))
      (fun (g : ℤ) (x : Pointed (trivialBicharacter ℚ ℤ)) => AddMonoidHom.id ℤ x.deg = g) {0}
      (fun z : Unit => (⟨(0 : Unit →+ ℤ) z⟩ : Pointed (trivialBicharacter ℚ ℤ))) := by
  refine isRelativeModular_pointed (trivialBicharacter ℚ ℤ) (AddMonoidHom.id ℤ) 0
    isSmallSymmetric_singleton_zero (fun a c _ => Subsingleton.elim a c) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ => 1) (fun _ _ _ => (one_mul 1).symm) (fun _ _ _ => (one_mul 1).symm)
    (fun _ _ => (one_mul 1)) (fun _ => 1) (fun g _ => g) 1 one_ne_zero (fun _ _ _ => rfl)
    (fun g _ x hx => ?_) (fun _ _ => Nat.cast_one)
    (fun g h _ _ i j hij => absurd (Subsingleton.elim i j) hij)
  exact ⟨0, ⟨(), by simpa using hx⟩, fun i _ => Subsingleton.elim i 0⟩

/-! ### Non-examples -/

/-- The set of all degrees is not small: the lines indexed by the integers are not relative
modular with every degree declared non-generic. -/
theorem not_isRelativeModular_univ :
    ¬ IsDeRenziRelativeModular ℚ (quadraticTwist (trivialBicharacter ℚ ℤ))
      (fun (g : ℤ) (x : Pointed (trivialBicharacter ℚ ℤ)) => AddMonoidHom.id ℤ x.deg = g)
      Set.univ (fun z : Unit => (⟨(0 : Unit →+ ℤ) z⟩ : Pointed (trivialBicharacter ℚ ℤ))) := by
  intro h
  obtain ⟨g, hg⟩ := h.exists_notMem
  exact hg (Set.mem_univ g)

/-- The set of non-generic degrees is small: the two lines indexed by `ℤ/2`, graded by their index,
are not relative modular with `0` as the only non-generic degree, because `{0}` and its translate
`{1}` cover `ℤ/2`. -/
theorem not_isRelativeModular_half :
    ¬ IsDeRenziRelativeModular ℚ (quadraticTwist (trivialBicharacter ℚ (ZMod 2)))
      (fun (g : ZMod 2) (x : Pointed (trivialBicharacter ℚ (ZMod 2))) =>
        AddMonoidHom.id (ZMod 2) x.deg = g) {0}
      (fun z : Unit => (⟨(0 : Unit →+ ZMod 2) z⟩ : Pointed (trivialBicharacter ℚ (ZMod 2)))) :=
  fun h => not_isSmallSymmetric_of_finite (Set.singleton_nonempty 0) h.small

/-- Some generic degree has an object: the category of lines with one simple object, placed in the
degree `0` of the integers, is not relative modular with `0` as the only non-generic degree. All
the other conditions hold, since those on the generic degrees say nothing there, but the Kirby
colours are empty sums. -/
theorem not_isRelativeModular_concentrated :
    ¬ IsDeRenziRelativeModular ℚ (quadraticTwist (trivialBicharacter ℚ Unit))
      (fun (g : ℤ) (x : Pointed (trivialBicharacter ℚ Unit)) => (0 : Unit →+ ℤ) x.deg = g) {0}
      (fun z : Unit => (⟨(0 : Unit →+ Unit) z⟩ : Pointed (trivialBicharacter ℚ Unit))) :=
  fun h => by
    obtain ⟨g, hg, V, hV, -⟩ := h.exists_generic_isSimple
    exact hg hV.symm

/-- Degrees must add under tensor products: the lines indexed by `ℤ/4`, with the degree of a
line given by the permutation of `ℤ/4` that exchanges `1` and `2`, are not relative modular. -/
theorem not_isRelativeModular_swap :
    ¬ IsDeRenziRelativeModular ℚ (quadraticTwist (trivialBicharacter ℚ (ZMod 4)))
      (fun (g : ZMod 4) (x : Pointed (trivialBicharacter ℚ (ZMod 4))) =>
        Example.swap12 x.deg = g) ∅
      (fun z : Unit =>
        (⟨(0 : Unit →+ ZMod 4) z⟩ : Pointed (trivialBicharacter ℚ (ZMod 4)))) := by
  intro h
  have h1 : Example.swap12 ((1 : ZMod 4) + 1) = 2 + 2 :=
    h.grading.tensor_mem (V := ⟨1⟩) (W := ⟨1⟩) (g := 2) (h := 2) (by decide) (by decide)
  revert h1
  decide

/-- A symmetric category with two simple objects is not modular: the two lines indexed by
`ℤ/2` with the trivial braiding are not relative modular for the trivial grading group, the
trivial periodicity group and the empty set of degrees, because the circle coloured by the sum
of the two lines does not separate them. -/
theorem not_isRelativeModular_symmetric :
    ¬ IsDeRenziRelativeModular ℚ (quadraticTwist (trivialBicharacter ℚ (ZMod 2)))
      (fun (g : Unit) (x : Pointed (trivialBicharacter ℚ (ZMod 2))) =>
        (0 : ZMod 2 →+ Unit) x.deg = g) ∅
      (fun z : Unit =>
        (⟨(0 : Unit →+ ZMod 2) z⟩ : Pointed (trivialBicharacter ℚ (ZMod 2)))) := by
  intro h
  obtain ⟨t, n, S, hS, ζ, ht, -, -, h1, -, h3⟩ := h.exists_trace
  have hg : (() : Unit) ∉ (∅ : Set Unit) := Set.notMem_empty _
  obtain ⟨i₀, ⟨z₀, ⟨e₀⟩⟩, -⟩ := (h1 () hg).2 ⟨0⟩ rfl (isSimple _)
  obtain ⟨i₁, ⟨z₁, ⟨e₁⟩⟩, -⟩ := (h1 () hg).2 ⟨1⟩ rfl (isSimple _)
  have hd₀ : (0 : ZMod 2) = 0 + (S () i₀).deg := deg_eq_of_iso e₀
  have hd₁ : (1 : ZMod 2) = 0 + (S () i₁).deg := deg_eq_of_iso e₁
  have hne : i₀ ≠ i₁ := by
    intro h01
    rw [h01, ← hd₁] at hd₀
    exact absurd hd₀ (by decide)
  refine sum_smul_ne_zero _ ht (S ()) (hS ()) _ (fun l => ?_) i₀ ((h1 () hg).1 i₀).2.2.2
    (h3 () () hg hg i₀ i₁ hne)
  rw [encircle, scalar_rightPartialTrace_quadraticTwist, scalar_comp, scalar_braiding_hom,
    scalar_braiding_hom]
  exact one_mul 1

/-- The realisation is free: the toric code with the unit object as both objects `σ z`,
`z ∈ ℤ/2`, is not relative modular, although the unit object has degree `0`, trivial twist and
trivial double braidings. -/
theorem not_isRelativeModular_constant :
    ¬ IsDeRenziRelativeModular ℚ (quadraticTwist (toricBicharacter ℚ))
      (fun (g : Unit) (x : Pointed (toricBicharacter ℚ)) =>
        (0 : ZMod 2 × ZMod 2 →+ Unit) x.deg = g) ∅
      (fun z : ZMod 2 =>
        (⟨(0 : ZMod 2 →+ ZMod 2 × ZMod 2) z⟩ : Pointed (toricBicharacter ℚ))) := by
  intro h
  exact (h.sigma_free 1 (by decide) ⟨0⟩ (isSimple _)).2.false (isoOfUnit 1 (add_zero 0))

/-- The objects `σ z` are bosons: the toric code graded by `x₁ + x₂`, with the powers of the
fermion `(1, 1)` as the objects `σ z`, is not relative modular, although the fermion is a free
realisation of `ℤ/2` in degree `0` with one orbit in each degree. -/
theorem not_isRelativeModular_fermion :
    ¬ IsDeRenziRelativeModular ℚ (quadraticTwist (toricBicharacter ℚ))
      (fun (g : ZMod 2) (x : Pointed (toricBicharacter ℚ)) =>
        (AddMonoidHom.fst (ZMod 2) (ZMod 2) + AddMonoidHom.snd (ZMod 2) (ZMod 2)) x.deg = g) ∅
      (fun z : ZMod 2 => (⟨((AddMonoidHom.id (ZMod 2)).prod (AddMonoidHom.id (ZMod 2))) z⟩ :
        Pointed (toricBicharacter ℚ))) := by
  intro h
  have h1 := congrArg scalar (h.sigma_twist 1)
  rw [quadraticTwist, scalar_autOfUnits_hom_app] at h1
  replace h1 : ((toricBicharacter ℚ).quadratic (1, 1) : ℚ) = 1 := h1.trans (scalar_id _)
  norm_num [Bicharacter.quadratic, toricBicharacter, Bicharacter.ofSign_toFun, toricSign] at h1

/-- The objects `σ z` have degree `0`: the two lines indexed by `ℤ/2` with the trivial braiding,
graded by their index, are not relative modular with both of them as the objects `σ z`. -/
theorem not_isRelativeModular_sigma_degree :
    ¬ IsDeRenziRelativeModular ℚ (quadraticTwist (trivialBicharacter ℚ (ZMod 2)))
      (fun (g : ZMod 2) (x : Pointed (trivialBicharacter ℚ (ZMod 2))) =>
        AddMonoidHom.id (ZMod 2) x.deg = g) ∅
      (fun z : ZMod 2 =>
        (⟨AddMonoidHom.id (ZMod 2) z⟩ : Pointed (trivialBicharacter ℚ (ZMod 2)))) := by
  intro h
  have h1 : AddMonoidHom.id (ZMod 2) (1 : ZMod 2) = 0 := h.sigma_mem 1
  revert h1
  decide

/-- The double braidings with the objects `σ z` depend on the degree only: two layers of the
toric code, with the trivial grading group and the two electric charges as periodicity group,
are not relative modular, although representatives of the four orbits can be chosen that are
separated by their circles. -/
theorem not_isRelativeModular_pairing :
    ¬ IsDeRenziRelativeModular ℚ (quadraticTwist Example.doubleToric)
      (fun (g : Unit) (x : Pointed Example.doubleToric) =>
        (0 : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) →+ Unit) x.deg = g) ∅
      (fun z : ZMod 2 × ZMod 2 =>
        (⟨Example.electric z⟩ : Pointed Example.doubleToric)) := by
  intro h
  obtain ⟨ψ, hψ, -, hd⟩ := h.exists_pairing
  have h0 : ψ () (1, 0) = 1 := mul_eq_left.1 (hψ () () (1, 0)).symm
  have h1 := congrArg scalar (hd () ⟨((0, 1), (0, 0))⟩ rfl (1, 0))
  rw [h0, doubleBraiding_eq_smul, scalar_smul, scalar_smul, scalar_id] at h1
  norm_num [Example.doubleToric, Example.electric, Example.doubleToricSign,
    Bicharacter.ofSign_toFun, toricSign] at h1

/-- The circle coloured by the Kirby colour of any generic degree does not vanish: the category
of lines with one simple object, graded by `ℤ/2` with that object in degree `0`, is not relative
modular, because the degree `1` has no simple object and the sum over it is empty. -/
theorem not_isRelativeModular_empty_degree :
    ¬ IsDeRenziRelativeModular ℚ (quadraticTwist (trivialBicharacter ℚ Unit))
      (fun (g : ZMod 2) (x : Pointed (trivialBicharacter ℚ Unit)) =>
        (0 : Unit →+ ZMod 2) x.deg = g) ∅
      (fun z : Unit => (⟨(0 : Unit →+ Unit) z⟩ : Pointed (trivialBicharacter ℚ Unit))) := by
  intro h
  obtain ⟨t, n, S, hS, ζ, ht, -, hζ, h1, h2, -⟩ := h.exists_trace
  have h0 : (0 : ZMod 2) ∉ (∅ : Set (ZMod 2)) := Set.notMem_empty _
  have h0' : (1 : ZMod 2) ∉ (∅ : Set (ZMod 2)) := Set.notMem_empty _
  obtain ⟨i, -, -⟩ := (h1 0 h0).2 ⟨()⟩ rfl (isSimple _)
  have : IsEmpty (Fin (n 1)) := ⟨fun l => absurd ((h1 1 h0').1 l).1 (zero_ne_one (α := ZMod 2))⟩
  have h3 := congrArg scalar (h2 0 1 h0 h0' i)
  rw [Finset.univ_eq_empty, Finset.sum_empty, scalar_zero, scalar_smul, scalar_comp,
    scalar_twistedEvaluation_quadraticTwist, scalar_coevaluation] at h3
  simp only [mul_one, smul_eq_mul] at h3
  exact div_ne_zero hζ ((h1 0 h0).1 i).2.2.2 h3.symm

/-- The Kirby colour of a generic degree has non-zero dimension: over the field with two elements
the two lines indexed by `ℤ/2` with the trivial braiding are not relative modular for the trivial
grading group, the trivial periodicity group and the empty set of degrees, because the circle
coloured by the sum of the two lines is zero around every strand. -/
theorem not_isRelativeModular_charTwo :
    ¬ IsDeRenziRelativeModular (ZMod 2) (quadraticTwist (trivialBicharacter (ZMod 2) (ZMod 2)))
      (fun (g : Unit) (x : Pointed (trivialBicharacter (ZMod 2) (ZMod 2))) =>
        (0 : ZMod 2 →+ Unit) x.deg = g) ∅
      (fun z : Unit =>
        (⟨(0 : Unit →+ ZMod 2) z⟩ : Pointed (trivialBicharacter (ZMod 2) (ZMod 2)))) := by
  intro h
  obtain ⟨t, n, S, hS, ζ, ht, -, hζ, h1, h2, -⟩ := h.exists_trace
  have hg : (() : Unit) ∉ (∅ : Set Unit) := Set.notMem_empty _
  have hbij : Function.Bijective fun i : Fin (n ()) => (S () i).deg := by
    refine ⟨fun i j hij => ?_, fun x => ?_⟩
    · refine ((h1 () hg).2 (S () i) rfl (isSimple _)).unique ⟨(), ?_⟩ ⟨(), ?_⟩
      · exact (nonempty_iso_iff _ _).2 (zero_add (S () i).deg).symm
      · exact (nonempty_iso_iff _ _).2 (hij.trans (zero_add (S () j).deg).symm)
    · obtain ⟨i, ⟨z, ⟨e⟩⟩, -⟩ := (h1 () hg).2 ⟨x⟩ rfl (isSimple _)
      exact ⟨i, ((deg_eq_of_iso e).trans (zero_add (S () i).deg)).symm⟩
  have hn : n () = 2 := by simpa using Fintype.card_of_bijective hbij
  have i₀ : Fin (n ()) := ⟨0, by omega⟩
  have h0 : ∑ l, t ⟨S () l, hS () l⟩ (𝟙 (S () l)) •
      encircle (quadraticTwist (trivialBicharacter (ZMod 2) (ZMod 2))) (S () l)
        (S () i₀ ⊗ (S () i₀)ᘁ) = 0 := by
    refine hom_ext ?_
    rw [scalar_sum, scalar_zero]
    have h4 : ∀ l, scalar (t ⟨S () l, hS () l⟩ (𝟙 (S () l)) •
        encircle (quadraticTwist (trivialBicharacter (ZMod 2) (ZMod 2))) (S () l)
          (S () i₀ ⊗ (S () i₀)ᘁ)) =
        t ⟨𝟙_ (Pointed (trivialBicharacter (ZMod 2) (ZMod 2))), projective _⟩ (𝟙 _) := by
      intro l
      rw [scalar_smul, encircle, scalar_rightPartialTrace_quadraticTwist, scalar_comp,
        scalar_braiding_hom, scalar_braiding_hom, isRightTrace_id_eq _ ht]
      exact mul_one _
    rw [Finset.sum_congr rfl fun l _ => h4 l, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      hn, nsmul_eq_mul]
    exact zero_mul _
  have h3 := congrArg scalar (h0.symm.trans (h2 () () hg hg i₀))
  rw [scalar_zero, scalar_smul, scalar_comp, scalar_twistedEvaluation_quadraticTwist,
    scalar_coevaluation, mul_one, smul_eq_mul, mul_one] at h3
  exact div_ne_zero hζ ((h1 () hg).1 i₀).2.2.2 h3.symm

/-- Every object is a sum of homogeneous objects: the two lines indexed by `ℤ/2` are not relative
modular when only the line indexed by `0` is given a degree, although that line alone meets all
the other conditions. -/
theorem not_isRelativeModular_inhomogeneous :
    ¬ IsDeRenziRelativeModular ℚ (quadraticTwist (trivialBicharacter ℚ (ZMod 2)))
      (fun (_ : Unit) (x : Pointed (trivialBicharacter ℚ (ZMod 2))) => x.deg = 0) ∅
      (fun z : Unit =>
        (⟨(0 : Unit →+ ZMod 2) z⟩ : Pointed (trivialBicharacter ℚ (ZMod 2)))) := by
  intro h
  obtain ⟨n, g, W, c, hc, ⟨hl⟩, hW⟩ := h.exists_decomposition ⟨1⟩
  have h1 : ∀ i, c.ι i = 0 := fun i => eq_zero_of_deg_ne _ fun he => by
    rw [hc] at he
    exact zero_ne_one (α := ZMod 2) ((hW i).symm.trans he)
  refine id_ne_zero c.pt ?_
  rw [← IsBilimit.total hl]
  simp [h1]

end Pointed

/-! ### Two lines with an odd morphism of square zero -/

/-- Two lines with an odd morphism of square zero, with the trivial braiding. -/
noncomputable instance : BraidedCategory ShiftedLine where
  braiding x y := ShiftedLine.isoOfEq (add_comm x.deg y.deg)
  braiding_naturality_right _ _ _ f := ShiftedLine.hom_ext (by simp)
  braiding_naturality_left f _ := ShiftedLine.hom_ext (by simp)
  hexagon_forward _ _ _ := ShiftedLine.hom_ext (by simp)
  hexagon_reverse _ _ _ := ShiftedLine.hom_ext (by simp)

/-- Simple objects of generic degree that are not isomorphic have no morphisms between them but
zero: the two lines with an odd morphism between them, in one degree and with both of them as the
objects `σ t`, `t ∈ ℤ/2`, are not relative modular, although each object is simple and there is one
orbit. -/
theorem not_isRelativeModular_shiftedLine :
    ¬ IsDeRenziRelativeModular ℚ (Iso.refl (𝟭 ShiftedLine))
      (fun _ : Unit => (⊤ : ObjectProperty ShiftedLine)) ∅
      (fun t : ZMod 2 => (⟨t⟩ : ShiftedLine)) := by
  intro h
  exact ShiftedLine.shift_ne_zero <| (h.generic_semisimple () (Set.notMem_empty _)).2 _ _ trivial
    trivial (ShiftedLine.isSimple _) (ShiftedLine.isSimple _) ShiftedLine.isEmpty_iso _

/-! ### Rational representations of the group of order three -/

/-- The generic degrees are semisimple: the rational representations of the group of order three,
in one degree and with the unit object as the only object `σ t`, are not relative modular, although
the unit object is up to isomorphism the only object whose endomorphisms are the scalars. -/
theorem not_isRelativeModular_cyclicThree :
    ¬ IsDeRenziRelativeModular ℚ (Iso.refl (𝟭 CyclicThree.Rep))
      (fun _ : Unit => (⊤ : ObjectProperty CyclicThree.Rep)) ∅
      (fun _ : Unit => 𝟙_ CyclicThree.Rep) := by
  intro h
  obtain ⟨n, W, b, hb, hl, hW⟩ :=
    (h.generic_semisimple () (Set.notMem_empty _)).1 CyclicThree.regular trivial
  exact CyclicThree.not_exists_bicone_regular ⟨n, W, b, hb, hl, fun i => (hW i).2⟩

/-! ### The unrolled quantum group of `sl(2)` -/

section Unrolled

open QuantumGroup.UnrolledSl2

/-- The example of the source: the weight modules of the unrolled quantum group of `sl(2)` at
`q = exp (π i / r)`, for `r ≥ 2` not divisible by `4`, graded by `ℂ / 2ℤ`, are modular relative
to the classes of the integers and the one-dimensional modules `σ ^ k`. The simple objects of
non-integral degree are the modules `V_α` of dimension `r`, which are projective and not
invertible, and the objects of a degree are direct sums of them. -/
theorem isRelativeModular_unrolledSl2 (r : ℕ) [NeZero r] (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) :
    IsDeRenziRelativeModular ℂ (WeightModuleB.twist r) (WeightModuleB.hasDegree r)
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
      (sigmaModule r) where
  small := WeightModuleB.isSmallSymmetric_range_intCast
  grading := WeightModuleB.isGrading_hasDegree
  ribbon := WeightModuleB.isRibbon_of_ribbonSum _
    fun V v => (WeightModuleB.ribbonOperatorEquiv V).apply_symm_apply v
  unit_simple := WeightModuleB.isSimple_tensorUnit
  exists_decomposition := fun V => WeightModuleB.exists_decomposition V
  monoidal := WeightModuleB.nonempty_monoidal_sigmaModule
  sigma_mem := WeightModuleB.hasDegree_sigmaModule
  sigma_twist := WeightModuleB.hom_app_sigmaModule_of_ribbonSum (WeightModuleB.twist r)
    (fun V v => (WeightModuleB.ribbonOperatorEquiv V).apply_symm_apply v) h4
  sigma_free := fun _ ht V hV => WeightModuleB.sigmaModule_free ht V hV
  exists_pairing := WeightModuleB.exists_pairing
  generic_semisimple := fun _ hg => WeightModuleB.generic_semisimple hg
  exists_generic_isSimple :=
    ⟨_, half_notMem_range_intCast, _, WeightModuleB.hasDegree_typicalModule_degreeParameter _ 0,
      WeightModuleB.isSimple_typicalModule _⟩
  exists_trace := WeightModuleB.exists_trace_typicalModule hr

/-- The first identity of the Kirby colours in the example of the source, with its constants:
for `α` and `γ` not integers, the sum over `l < r'` (`r' = r` for odd `r` and `r / 2` for even
`r`) of the modified dimension `d(γ + 2 l)` times the circle coloured `V_(γ + 2 l)` around
`V_α ⊗ (V_α)^*` is `r² r' / d(α)` times the evaluation on the other side followed by the
coevaluation. The modularity parameter `r² r'` is divided by the modified dimension of `V_α`,
which depends on `α`. -/
theorem sum_modifiedDim_smul_encircle_typicalModule {r : ℕ} [NeZero r] (hr : 2 ≤ r) {m : ℕ}
    (hm : m = if Even r then r / 2 else r) {α γ : ℂ} (hα : ∀ a : ℤ, α ≠ a)
    (hγ : ∀ a : ℤ, γ ≠ a) :
    ∑ l : Fin m, CGP.modifiedDim r (γ + 2 * (l : ℕ)) •
        encircle (WeightModuleB.twist r) (typicalModule r (γ + 2 * (l : ℕ)))
          (typicalModule r α ⊗ (typicalModule r α)ᘁ) =
      ((r : ℂ) ^ 2 * m / CGP.modifiedDim r α) •
        (ModifiedTrace.twistedEvaluation (WeightModuleB.twist r) (typicalModule r α) ≫
          η_ (typicalModule r α) (typicalModule r α)ᘁ) :=
  WeightModuleB.sum_modifiedDim_smul_encircle (WeightModuleB.twist r)
    (fun V v => (WeightModuleB.ribbonOperatorEquiv V).apply_symm_apply v) hr hm hα hγ

end Unrolled

end RelativeModular
