/-
Tests of trifunctors.
-/
import Canon.Lemmas.Bicategory.DeloopFour
import Canon.Lemmas.RefinedNotions.SegalForm.Composite
import Canon.Lemmas.RefinedNotions.SegalForm.Monoidal
import Canon.Lemmas.RefinedNotions.SegalForm.Words
import Canon.Lemmas.StatementNotions.SegalTricategory.Algebraic
import Canon.Lemmas.StatementNotions.Tricategory.GrayNerve
import Canon.Lemmas.StatementNotions.Tricategory.NerveSegal
import Canon.Lemmas.StatementNotions.Tricategory.OfPseudofunctor
import Canon.Lemmas.StatementNotions.Tricategory.OrderedMonoid
import Canon.Lemmas.StatementNotions.Tricategory.SimplicialCocycle
import Canon.Lemmas.StatementNotions.Tricategory.TripleDeloop
import Canon.Lemmas.StatementNotions.Tricategory.TripleNerve
import Canon.Lemmas.StatementNotions.Trifunctor.MonoidalAction
import Canon.StatementNotions.Trifunctor
import Mathlib.Data.ZMod.Basic

/-!
# Tests of trifunctors

The source of most of these trifunctors is a simplicial set, as the nerve of a group `G`, which is
`G` as a tricategory with one object.

* `isSegal_locallyDiscrete_iff`, `isSegal_diagram_iff`, `isSegal_const_iff`: the Segal condition for
  diagrams of categories, for simplicial sets and for constant diagrams.
* `exists_isTriequivalence`: a diagram with the Segal condition is a tricategory.
* `isSegal_gray`: a Gray category has a Segal form.
* `ext_of_strings`: a trifunctor is given by its values on strings of at most three arrows.
* `nonempty_trifunctor_iff`: the source of a trifunctor is a tricategory.
* `exists_trifunctor_one_iff`: the trifunctors to an ordered monoid are the multiplicative functions
  of 1-simplices.
* `exists_trifunctor_two_iff`: the trifunctors to the double delooping `B²A` of an abelian group `A`
  are the 2-cocycles with values in `A`.
* `exists_trifunctor_three_iff`: the trifunctors to the triple delooping `B³A` are the 3-cocycles.
* `exists_trifunctor_monoid_iff`: from a monoid, these are its 3-cocycles. The generator of
  `H³(ℤ/2, ℤ/2)` is one of them, by `exists_trifunctor_two`.
* `exists_trifunctor_pseudofunctor`: the pseudofunctors of bicategories are trifunctors.
* `hta1_iff`, `hta2_iff`: the axioms (HTA1) and (HTA2) in `B³A`, for any pentagonator, middle unit
  cells and interchange. Some cells satisfy them, by `hta1_mul` and `hta2_val_iff`, and some do not,
  by `not_hta1_mul` and `hta2_zero_iff`.
* `hta2_monoid_iff`: on a monoid, (HTA2) is an equation for two elements.
* `eq_of_strict`: if `χ` and `ι` are strict, `ω`, `γ` and `δ` do not see 1-morphisms of the source.
* `constant`: the constant trifunctor to `B³A`, for any pentagonator, middle unit cells and
  interchange.
* `ofAddMonoidHom`: an additive map, as a trifunctor of triple deloopings.
* `exists_trifunctor_monoidal_iff`: the trifunctors from a monoid to a monoidal bicategory are the
  monoidal homomorphisms; by `tensorComparison_hta1_iff` and `tensorComparison_hta2_iff` they have
  the same two axioms.
* `hta1_words_iff`, `hta2_words_iff`: for all monoidal bicategories, with their own pentagonators
  and middle unit cells, the two axioms are those of a monoidal homomorphism. By
  `hta1_homomorphism_iff` and `hta2_homomorphism_iff` this holds on every Segal form of the source.
  The values for `B³ℤ/4` are in `hta1_deloopFour_iff` and `hta2_deloopFour_iff`.
* `exists_trifunctor_homomorphism`: a monoidal homomorphism is a trifunctor on every Segal form of
  its source.
* `exists_monoidalBicategory`: a Segal diagram with one object is a monoidal bicategory.
-/

namespace StatementNotions.TrifunctorTests

universe w v u w' v' u' u₀ uO a b w₁ v₁ u₁

noncomputable section

open CategoryTheory Opposite CobordismLurie AlgebraicTricategory Trifunctor Cocycle
open CategoryTheory.Bicategory hiding idNat pasteNat
open DoubleDeloop hiding tensor
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod Simplicial

section Segal

variable {O : Type uO}

/-- **For a diagram of categories, this is the usual Segal condition.** -/
theorem isSegal_locallyDiscrete_iff {Q : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{v, u}} :
    IsSegal (Q ⋙ locallyDiscrete) ↔ IsSegalDiagram Q := by
  refine ⟨fun h s => ?_, isSegal_locallyDiscrete⟩
  obtain ⟨h₁, h₂⟩ := (spineEdge_iff (P := fun t f =>
    (∀ a b, (Functor.pi' fun i =>
      ((Q ⋙ locallyDiscrete).map (f i).op).mapFunctor a b).IsEquivalence) ∧
      ∀ b : ∀ i, (Q ⋙ locallyDiscrete).obj (op (t i)), ∃ a, ∀ i,
        Equivalent _ (((Q ⋙ locallyDiscrete).map (f i).op).obj a) (b i))).2 (h s)
  refine ⟨⟨fun {a b f g} hfg => ?_⟩, ⟨fun {a b} f => ?_⟩, ⟨fun b => ?_⟩⟩
  · have := h₁ ⟨a⟩ ⟨b⟩
    obtain ⟨η, -⟩ := this.full.map_surjective (X := ⟨f⟩) (Y := ⟨g⟩) fun i =>
      eqToHom (congrArg Discrete.mk (congrFun hfg i))
    exact Discrete.eq_of_hom η
  · have := h₁ ⟨a⟩ ⟨b⟩
    obtain ⟨g, ⟨e⟩⟩ := this.essSurj.mem_essImage fun i => ⟨f i⟩
    exact ⟨g.as, funext fun i => Discrete.eq_of_hom (e.hom i)⟩
  · obtain ⟨a, ha⟩ := h₂ fun i => ⟨b i⟩
    exact ⟨a.as, ⟨Pi.isoMk fun i => (equivalent_locallyDiscrete_iff.1 (ha i)).some⟩⟩

/-- **For a simplicial set, the simplices are the strings of 1-simplices**, as in the nerve of a
monoid. -/
theorem isSegal_diagram_iff {X : SSet.{u}} : IsSegal (diagram X) ↔
    ∀ n, Function.Bijective fun (x : X _⦋n⦌) (i : Fin n) =>
      X.map (SimplexCategory.mkOfSucc i).op x := by
  refine ⟨fun h n => ⟨fun x y hxy => ?_, fun f => ?_⟩, isSegal_diagram⟩
  · have := (h ⟨n, fun _ => ⟨⟩⟩).1 ⟨⟨x⟩⟩ ⟨⟨y⟩⟩
    obtain ⟨g, -⟩ := this.essSurj.mem_essImage fun i =>
      ⟨eqToHom (congrArg Discrete.mk (congrFun hxy i))⟩
    exact Discrete.eq_of_hom g.as
  · obtain ⟨x, hx⟩ := (h ⟨n, fun _ => ⟨⟩⟩).2 fun i => ⟨⟨f i⟩⟩
    exact ⟨x.as.as, funext fun i =>
      Discrete.eq_of_hom (equivalent_locallyDiscrete_iff.1 (hx i)).some.hom⟩

/-- **There is one string without arrows, also up to 2-morphisms**: a constant diagram with the
value `B²M` satisfies the Segal condition for trivial `M` alone. -/
theorem isSegal_const_iff {M : Type} [AddCommGroup M] :
    IsSegal ((Functor.const (LabelledSimplex PUnit.{1})ᵒᵖ).obj (Bicat.of (DoubleDeloop M))) ↔
      Subsingleton M := by
  refine ⟨fun h => ⟨fun x y => ?_⟩, fun _ s => ⟨fun a b => ?_, fun b => ?_⟩⟩
  · exact ((h ⟨0, fun _ => ⟨⟩⟩).1 (pt M) (pt M)).faithful.map_injective
      (a₁ := cell (𝟙 _) (𝟙 _) x) (a₂ := cell (𝟙 _) (𝟙 _) y) (funext fun i => i.elim0)
  · exact
      { faithful := ⟨fun _ => Subsingleton.elim (α := M) _ _⟩
        full := ⟨fun _ => ⟨(0 : M), funext fun _ => Subsingleton.elim (α := M) _ _⟩⟩
        essSurj := ⟨fun f => ⟨(𝟙 (pt M) :), ⟨Pi.isoMk fun i => isoOf (0 : M)⟩⟩⟩ }
  · exact ⟨pt M, fun _ => ⟨⟨⟩, ⟨⟩, ⟨isoOf (0 : M)⟩, ⟨isoOf (0 : M)⟩⟩⟩

/-- A bicategory is a tricategory without 3-morphisms. -/
theorem isSegal_bicategoryNerve (A : Type u) [Bicategory.{w, v} A] :
    IsSegal (bicategoryNerve A ⋙ locallyDiscrete) :=
  isSegal_locallyDiscrete NerveSimplex.isSegalDiagram_bicategoryNerve

/-- **A diagram with the Segal condition is a tricategory**: there is an equivalent one in algebraic
form with the same objects, with a composition, identities, an associator, unitors and all their
coherence. -/
theorem exists_isTriequivalence {D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u}} (hD : IsSegal D) :
    ∃ (𝒯 : AlgebraicTricategory.{w, v, u, uO}) (E : Trifunctor D 𝒯),
      Function.Bijective E.obj ∧ E.IsTriequivalence :=
  SegalTricategory.exists_isTriequivalence hD

attribute [local instance] GrayNerve.piBicategory

/-- **A Gray category has a Segal form**: its strings are the families of composable 1-morphisms,
and the long edge of a triangle is the composite of the two short ones. By the coherence theorem of
Gordon, Power and Street, every tricategory is equivalent to a Gray category. -/
theorem isSegal_gray (G : GrayCategory.{w, v, u, uO}) : IsSegal (GrayNerve.diagram G) ∧
    ∀ a b c : G.Obj, ((GrayNerve.diagram G).map (edge₀₂ a b c).op :
        GrayNerve.Strings ![a, b, c] ⥤ᵖ GrayNerve.Strings ![a, c]).comp (GrayNerve.proj _ 0) =
      (SegalTricategory.pairing (GrayNerve.proj _ 0) (GrayNerve.proj _ 1)).comp (G.comp a b c) :=
  ⟨GrayNerve.isSegal_diagram, GrayNerve.diagram_edge₀₂ G⟩

end Segal

section Ext

variable {O : Type uO} {D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u}}
  {𝒯 : AlgebraicTricategory.{w', v', u', u₀}}

/-- **A trifunctor is given by its values on strings of at most three arrows**: by the values of the
objects and of the single arrows, by `χ` on two arrows, `ω` on three, `γ` and `δ` on one and `ι` on
the strings without arrows. -/
theorem ext_of_strings {E E' : Trifunctor D 𝒯} (hobj : E.obj = E'.obj)
    (hhom : ∀ v : Fin 2 → O, E.hom ⟨1, v⟩ (i := 0) (j := 1) (Fin.zero_le 1) ≍
      E'.hom ⟨1, v⟩ (i := 0) (j := 1) (Fin.zero_le 1))
    (hχ : ∀ v : Fin 3 → O, E.χ ⟨2, v⟩ (Fin.zero_le 1) (Fin.le_last 1) ≍
      E'.χ ⟨2, v⟩ (Fin.zero_le 1) (Fin.le_last 1))
    (hι : ∀ v : Fin 1 → O, E.ι ⟨0, v⟩ 0 ≍ E'.ι ⟨0, v⟩ 0)
    (hω : ∀ (v : Fin 4 → O) (τ : D.obj (op ⟨3, v⟩)),
      E.ω ⟨3, v⟩ (Fin.zero_le 1) (by decide : (1 : Fin 4) ≤ 2) (Fin.le_last 2) τ ≍
        E'.ω ⟨3, v⟩ (Fin.zero_le 1) (by decide : (1 : Fin 4) ≤ 2) (Fin.le_last 2) τ)
    (hγ : ∀ (v : Fin 2 → O) (τ : D.obj (op ⟨1, v⟩)),
      E.γ ⟨1, v⟩ (i := 0) (j := 1) (Fin.zero_le 1) τ ≍
        E'.γ ⟨1, v⟩ (i := 0) (j := 1) (Fin.zero_le 1) τ)
    (hδ : ∀ (v : Fin 2 → O) (τ : D.obj (op ⟨1, v⟩)),
      E.δ ⟨1, v⟩ (i := 0) (j := 1) (Fin.zero_le 1) τ ≍
        E'.δ ⟨1, v⟩ (i := 0) (j := 1) (Fin.zero_le 1) τ) : E = E' := by
  obtain ⟨_, obj, hom, h, χ, hχ₁, ι, hι₁, ω, _, hω₁, γ, _, hγ₁, δ, _, hδ₁, _, _⟩ := E
  obtain ⟨_, obj', hom', h', χ', hχ₂, ι', hι₂, ω', _, hω₂, γ', _, hγ₂, δ', _, hδ₂, _, _⟩ := E'
  obtain rfl : obj = obj' := hobj
  obtain rfl : @hom = @hom' := by
    funext s i j ij
    refine (h s (two ij) (i := 0) (j := 1) (Fin.zero_le 1)).symm.trans (Eq.trans ?_
      (h' s (two ij) (i := 0) (j := 1) (Fin.zero_le 1)))
    exact congrArg _ (eq_of_heq (hhom _))
  obtain rfl : @χ = @χ' := by
    funext s i j k ij jk
    refine eq_of_heq ((hχ₁ s (three ij jk) (i := 0) (j := 1) (k := 2) (by decide)
      (by decide)).symm.trans (HEq.trans ?_ (hχ₂ s (three ij jk) (i := 0) (j := 1) (k := 2)
        (by decide) (by decide))))
    exact heq_of_eq (congrArg _ (eq_of_heq (hχ _)))
  obtain rfl : ι = ι' := by
    funext s i
    refine eq_of_heq ((hι₁ s (one i) 0).symm.trans (HEq.trans ?_ (hι₂ s (one i) 0)))
    exact heq_of_eq (congrArg _ (eq_of_heq (hι _)))
  obtain rfl : @ω = @ω' := by
    funext s i j k l ij jk kl τ
    exact eq_of_heq ((hω₁ s (four ij jk kl) (i := 0) (j := 1) (k := 2) (l := 3) (by decide)
      (by decide) (by decide) τ).symm.trans ((hω _ _).trans (hω₂ s (four ij jk kl) (i := 0)
        (j := 1) (k := 2) (l := 3) (by decide) (by decide) (by decide) τ)))
  obtain rfl : @γ = @γ' := by
    funext s i j ij τ
    exact eq_of_heq ((hγ₁ s (two ij) (i := 0) (j := 1) (Fin.zero_le 1) τ).symm.trans
      ((hγ _ _).trans (hγ₂ s (two ij) (i := 0) (j := 1) (Fin.zero_le 1) τ)))
  obtain rfl : @δ = @δ' := by
    funext s i j ij τ
    exact eq_of_heq ((hδ₁ s (two ij) (i := 0) (j := 1) (Fin.zero_le 1) τ).symm.trans
      ((hδ _ _).trans (hδ₂ s (two ij) (i := 0) (j := 1) (Fin.zero_le 1) τ)))
  rfl

end Ext

section One

variable {X : SSet.{u}} {H : Type a} [Monoid H] [PartialOrder H] [MulLeftMono H] [MulRightMono H]

/-- The value of a trifunctor to an ordered monoid on a 1-simplex. -/
def valueHom (E : Trifunctor (diagram X) (ofBicategory (OrderedDeloop H))) (x : X _⦋1⦌) : H :=
  ((E.hom ⟨1, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (Fin.zero_le 1)).obj ⟨⟨x⟩⟩).as

theorem valueHom_face (E : Trifunctor (diagram X) (ofBicategory (OrderedDeloop H))) {n : ℕ}
    (x : X _⦋n⦌) {i j : Fin (n + 1)} (ij : i ≤ j) :
    valueHom E (face x (two ij)) = ((E.hom ⟨n, fun _ => ⟨⟩⟩ ij).obj ⟨⟨x⟩⟩).as :=
  congrArg (fun F => (F.obj ⟨⟨x⟩⟩).as)
    (E.hom_restrict ⟨n, fun _ => ⟨⟩⟩ (two ij) (i := 0) (j := 1) (Fin.zero_le 1))

/-- The trifunctors from a simplicial set to an ordered monoid are the multiplicative functions. -/
theorem exists_trifunctor_one_iff (hX : IsSegal (diagram X)) {φ : X _⦋1⦌ → H} :
    (∃ E : Trifunctor (diagram X) (ofBicategory (OrderedDeloop H)), valueHom E = φ) ↔
      (∀ x : X _⦋2⦌, φ (X.δ 2 x) * φ (X.δ 0 x) = φ (X.δ 1 x)) ∧
        ∀ x : X _⦋0⦌, φ (X.σ 0 x) = 1 := by
  rw [one_iff, one_unit_iff]
  constructor
  · rintro ⟨E, rfl⟩
    constructor
    · intro n x i j k ij jk
      simp only [valueHom_face]
      exact OrderedDeloop.eq_of_equivalence (E.χ ⟨n, fun _ => ⟨⟩⟩ ij jk) ⟨⟨x⟩⟩
    · intro n x i
      simp only [valueHom_face]
      exact (OrderedDeloop.eq_of_equivalence (E.ι ⟨n, fun _ => ⟨⟩⟩ i) ⟨⟨x⟩⟩).symm
  · rintro ⟨h₁, h₂⟩
    let F (s : LabelledSimplex PUnit) {i j : Fin (s.len + 1)} (ij : i ≤ j) :
        (diagram X).obj (op s) ⥤ᵖ LocallyDiscrete ((⟨⟩ : OrderedDeloop H) ⟶ ⟨⟩) :=
      toLocallyDiscrete (fun x => φ (face x.as.as (two ij)))
        (fun g => eqToHom (congrArg (fun x => φ (face x (two ij))) (eq_of_hom g).symm))
        (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
        fun _ _ => Subsingleton.elim _ _
    have hF (s : LabelledSimplex PUnit) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
        {i j : Fin (m + 1)} (ij : i ≤ j) :
        (restrict _ s θ).comp (F ⟨m, s.vert ∘ θ⟩ ij) = F s (θ.monotone ij) :=
      ext_of_isThin fun x => congrArg LocallyDiscrete.mk (congrArg φ (face_two ij x.as.as θ))
    exact ⟨{
      segal := hX
      obj _ := ⟨⟩
      hom s _ _ ij := F s ij
      hom_restrict s _ θ _ _ ij := hF s θ ij
      χ s _ _ _ ij jk := equivalenceOfNatural (fun x => eqToIso (h₁ x.as.as ij jk))
        fun _ => Subsingleton.elim _ _
      χ_restrict s _ θ _ _ _ ij jk := equivalence_heq_of_isThin
        (ext_of_isThin fun x => congrArg LocallyDiscrete.mk (congrArg₂ (fun y z => φ y * φ z)
          (face_two ij x.as.as θ) (face_two jk x.as.as θ))) (hF s θ _) _ _
      ι s i := equivalenceOfNatural (fun x => eqToIso (h₂ x.as.as i).symm)
        fun _ => Subsingleton.elim _ _
      ι_restrict s _ θ i := equivalence_heq_of_isThin rfl (hF s θ _) _ _
      ω _ _ _ _ _ _ _ _ _ := eqToIso (congrArg Discrete.mk (Subsingleton.elim _ _))
      ω_naturality _ _ _ _ _ _ _ _ _ _ _ := Subsingleton.elim _ _
      ω_restrict s _ θ _ _ _ _ ij jk kl x := iso_heq_of_isThin
        (congrArg LocallyDiscrete.mk (congr (congrArg₂ (fun y z t => φ y * φ z * φ t)
          (face_two ij x.as.as θ) (face_two jk x.as.as θ)) (face_two kl x.as.as θ)))
        (congrArg LocallyDiscrete.mk (congrArg φ (face_two _ x.as.as θ))) _ _
      γ _ _ _ _ _ := eqToIso (congrArg Discrete.mk (Subsingleton.elim _ _))
      γ_naturality _ _ _ _ _ _ _ := Subsingleton.elim _ _
      γ_restrict s _ θ _ _ ij x := iso_heq_of_isThin
        (congrArg LocallyDiscrete.mk (congrArg (fun y => 1 * φ y) (face_two ij x.as.as θ)))
        (congrArg LocallyDiscrete.mk (congrArg φ (face_two _ x.as.as θ))) _ _
      δ _ _ _ _ _ := eqToIso (congrArg Discrete.mk (Subsingleton.elim _ _))
      δ_naturality _ _ _ _ _ _ _ := Subsingleton.elim _ _
      δ_restrict s _ θ _ _ ij x := iso_heq_of_isThin
        (congrArg LocallyDiscrete.mk (congrArg (fun y => φ y * 1) (face_two ij x.as.as θ)))
        (congrArg LocallyDiscrete.mk (congrArg φ (face_two _ x.as.as θ))) _ _
      hta1 _ _ _ _ _ _ _ _ _ _ _ := Subsingleton.elim _ _
      hta2 _ _ _ _ _ _ _ := Subsingleton.elim _ _ },
      funext fun x => congrArg φ (face_self x _ fun t => by fin_cases t <;> rfl)⟩

end One

section Restrict

variable {Y : Type u} [Bicategory.{w, v} Y] {Z : Type u'} [Bicategory.{w', v'} Z]
  {B : Type b} [Bicategory.{a, uO} B] {x y z : B} (R : Z ⥤ᵖ Y)

theorem comp_tensor_ofBicategory (F : Y ⥤ᵖ (ofBicategory B).Hom x y)
    (G : Y ⥤ᵖ (ofBicategory B).Hom y z) : R.comp (tensor F G) = tensor (R.comp F) (R.comp G) :=
  ext_of_locallyDiscrete rfl HEq.rfl

theorem comp_identity_ofBicategory (x : B) :
    R.comp (identity (𝒯 := ofBicategory B) Y x) = identity (𝒯 := ofBicategory B) Z x :=
  ext_of_locallyDiscrete rfl HEq.rfl

end Restrict

section Two

variable {X : SSet.{u}} {A : Type a} [AddCommGroup A]

/-- Equal 2-morphisms of `B²A`, as 1-morphisms of a bicategory, have equal values. -/
theorem val_of_heq_ofBicategory {x y : DoubleDeloop A} {f g f' g' : LocallyDiscrete (x ⟶ y)}
    {η : f ⟶ g} {η' : f' ⟶ g'} (h : η ≍ η') : val A η.as = val A η'.as := by
  obtain rfl : f = f' := congrArg LocallyDiscrete.mk (rfl : f.as = f'.as)
  obtain rfl : g = g' := congrArg LocallyDiscrete.mk (rfl : g.as = g'.as)
  cases h
  rfl

variable (E : Trifunctor (diagram X) (ofBicategory (DoubleDeloop A)))

/-- The value of `χ` on a 2-simplex. -/
def valueχ (x : X _⦋2⦌) : A :=
  val A ((E.χ ⟨2, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (k := 2) (by decide) (by decide)).hom.app ⟨⟨x⟩⟩).as

/-- The value of `ι` on a vertex. -/
def valueι (x : X _⦋0⦌) : A :=
  val A ((E.ι ⟨0, fun _ => ⟨⟩⟩ 0).hom.app ⟨⟨x⟩⟩).as

variable {n : ℕ} (x : X _⦋n⦌) {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k)

theorem valueχ_face : valueχ E (face x (three ij jk)) =
    val A ((E.χ ⟨n, fun _ => ⟨⟩⟩ ij jk).hom.app ⟨⟨x⟩⟩).as := by
  have h {i j : Fin 3} (h : i ≤ j) := E.hom_restrict ⟨n, fun _ => ⟨⟩⟩ (three ij jk) h
  exact val_of_heq_ofBicategory (app_of_heq ((comp_tensor_ofBicategory _ _ _).trans
    (congrArg₂ tensor (h _) (h _))) (h _) (E.χ_hom_restrict ⟨n, fun _ => ⟨⟩⟩ (three ij jk) (i := 0)
      (j := 1) (k := 2) (by decide) (by decide)) ⟨⟨x⟩⟩)

theorem valueι_face (i : Fin (n + 1)) : valueι E (face x (one i)) =
    val A ((E.ι ⟨n, fun _ => ⟨⟩⟩ i).hom.app ⟨⟨x⟩⟩).as :=
  val_of_heq_ofBicategory (app_of_heq (comp_identity_ofBicategory _ _)
    (E.hom_restrict ⟨n, fun _ => ⟨⟩⟩ (one i) (le_refl 0))
    (E.ι_hom_restrict ⟨n, fun _ => ⟨⟩⟩ (one i) 0) ⟨⟨x⟩⟩)

/-- The trifunctors from a simplicial set to `B²A` are the 2-cocycles. -/
theorem exists_trifunctor_two_iff (hX : IsSegal (diagram X)) {φ : X _⦋2⦌ → A} {e : X _⦋0⦌ → A} :
    (∃ E : Trifunctor (diagram X) (ofBicategory (DoubleDeloop A)),
      valueχ E = φ ∧ valueι E = e) ↔
      (∀ x : X _⦋3⦌, ∑ t : Fin 4, (-1) ^ (t : ℕ) • φ (X.δ t x) = 0) ∧
        ∀ x : X _⦋1⦌, e (X.δ 1 x) + φ (X.σ 0 x) = 0 ∧ e (X.δ 0 x) + φ (X.σ 1 x) = 0 := by
  rw [two_iff, two_unit_iff]
  constructor
  · rintro ⟨E, rfl, rfl⟩
    constructor
    · intro n x i j k l ij jk kl
      have h := congrArg (fun y => val A y.as)
        (LocallyDiscrete.eq_of_hom (E.ω ⟨n, fun _ => ⟨⟩⟩ ij jk kl ⟨⟨x⟩⟩).hom)
      simp at h
      simp only [valueχ_face]
      exact (zero_add _).symm.trans h
    · intro n x i j ij
      have h := congrArg (fun y => val A y.as)
        (LocallyDiscrete.eq_of_hom (E.γ ⟨n, fun _ => ⟨⟩⟩ ij ⟨⟨x⟩⟩).hom)
      have h' := congrArg (fun y => val A y.as)
        (LocallyDiscrete.eq_of_hom (E.δ ⟨n, fun _ => ⟨⟩⟩ ij ⟨⟨x⟩⟩).hom)
      simp at h h'
      simp only [valueχ_face, valueι_face]
      exact ⟨h, h'⟩
  · rintro ⟨h₁, h₂⟩
    let F (s : LabelledSimplex PUnit) :
        (diagram X).obj (op s) ⥤ᵖ LocallyDiscrete ((⟨⟩ : DoubleDeloop A) ⟶ ⟨⟩) :=
      toLocallyDiscrete (fun _ => ⟨⟩) (fun _ => 𝟙 _) (fun _ => rfl) (fun _ => rfl)
        fun _ _ => (Category.comp_id _).symm
    have hF (s : LabelledSimplex PUnit) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1)) :
        (restrict _ s θ).comp (F ⟨m, s.vert ∘ θ⟩) = F s :=
      ext_of_locallyDiscrete rfl HEq.rfl
    have hφ (s : LabelledSimplex PUnit) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
        {i j k : Fin (m + 1)} (ij : i ≤ j) (jk : j ≤ k) (x : (diagram X).obj (op s)) :
        φ (face (face x.as.as θ) (three ij jk)) =
          φ (face x.as.as (three (θ.monotone ij) (θ.monotone jk))) :=
      congrArg φ (face_three _ _ _ _)
    have he (s : LabelledSimplex PUnit) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
        (i : Fin (m + 1)) (x : (diagram X).obj (op s)) :
        e (face (face x.as.as θ) (one i)) = e (face x.as.as (one (θ i))) :=
      congrArg e (face_one _ _)
    have hω (a b c d : A) (h : a + b = c + d) : (0 + ((0 + a) + b) : A) = (c + 0) + d := by
      simpa using h
    have hγ (a b : A) (h : a + b = 0) : ((a + 0) + b : A) = 0 := by simpa using h
    have hδ (a b : A) (h : a + b = 0) : ((0 + a) + b : A) = 0 := by simpa using h
    exact ⟨{
      segal := hX
      obj _ := ⟨⟩
      hom s _ _ _ := F s
      hom_restrict s _ θ _ _ ij := hF s θ
      χ s _ _ _ ij jk := equivalenceOfNatural (fun x => isoOf (φ (face x.as.as (three ij jk))))
        fun g => val_injective (by
          rw [eq_of_hom g]
          exact (congrArg (· + _) (add_zero (0 : A))).trans (add_comm _ _))
      χ_restrict s _ θ _ _ _ ij jk := equivalence_heq_of_app
        ((comp_tensor_ofBicategory _ _ _).trans (congrArg₂ tensor (hF s θ) (hF s θ))) (hF s θ)
        (heq_of_eq (funext fun x => Discrete.ext (hφ s θ ij jk x)))
      ι s i := equivalenceOfNatural (fun x => isoOf (e (face x.as.as (one i))))
        fun g => val_injective (by
          rw [eq_of_hom g]
          exact add_comm _ _)
      ι_restrict s _ θ i := equivalence_heq_of_app (comp_identity_ofBicategory _ _) (hF s θ)
        (heq_of_eq (funext fun x => Discrete.ext (he s θ i x)))
      ω _ _ _ _ _ ij jk kl x := eqToIso (Discrete.ext (hω _ _ _ _ (h₁ x.as.as ij jk kl)))
      ω_naturality _ _ _ _ _ _ _ _ _ _ _ := Subsingleton.elim _ _
      ω_restrict s _ θ _ _ _ _ ij jk kl x := iso_heq
        (Discrete.ext (congrArg₂ (fun a b : A => (0 + ((0 + a) + b) : A)) (hφ s θ _ _ x)
          (hφ s θ _ _ x)))
        (Discrete.ext (congrArg₂ (fun a b : A => ((a + 0) + b : A)) (hφ s θ _ _ x)
          (hφ s θ _ _ x))) _ _
      γ _ _ _ ij x := eqToIso (Discrete.ext (hγ _ _ (h₂ x.as.as ij).1))
      γ_naturality _ _ _ _ _ _ _ := Subsingleton.elim _ _
      γ_restrict s _ θ _ _ ij x := iso_heq (Discrete.ext (congrArg₂
        (fun a b : A => ((a + 0) + b : A)) (he s θ _ x) (hφ s θ _ _ x))) rfl _ _
      δ _ _ _ ij x := eqToIso (Discrete.ext (hδ _ _ (h₂ x.as.as ij).2))
      δ_naturality _ _ _ _ _ _ _ := Subsingleton.elim _ _
      δ_restrict s _ θ _ _ ij x := iso_heq (Discrete.ext (congrArg₂
        (fun a b : A => ((0 + a) + b : A)) (he s θ _ x) (hφ s θ _ _ x))) rfl _ _
      hta1 _ _ _ _ _ _ _ _ _ _ _ := Subsingleton.elim _ _
      hta2 _ _ _ _ _ _ _ := Subsingleton.elim _ _ },
      funext fun x => congrArg φ (face_self x _ fun t => by fin_cases t <;> rfl),
      funext fun x => congrArg e (face_self x _ fun t => by fin_cases t; rfl)⟩

end Two

section Values

variable {X : Type u} [Bicategory.{w, v} X] {A : Type a} [AddCommGroup A] {c m p : A}
  {x y z : (tripleDeloop c m p).Obj} (F : X ⥤ᵖ (tripleDeloop c m p).Hom x y)
  (G : X ⥤ᵖ (tripleDeloop c m p).Hom y z)

@[simp] theorem val_tensor_map₂ {τ τ' : X} {f g : τ ⟶ τ'} (η : f ⟶ g) :
    val A ((tensor F G).map₂ η) = val A (F.map₂ η) + val A (G.map₂ η) := rfl

@[simp] theorem val_tensor_mapId (τ : X) :
    val A ((tensor F G).mapId τ).hom = val A (F.mapId τ).hom + val A (G.mapId τ).hom - c := by
  change (val A (F.map₂ (𝟙 (𝟙 τ))) + val A (G.map₂ (𝟙 (𝟙 τ)))) +
    ((val A (F.mapId τ).hom + val A (G.mapId τ).hom) + -c) = _
  simp [sub_eq_add_neg]

@[simp] theorem val_tensor_mapComp {τ τ' τ'' : X} (f : τ ⟶ τ') (g : τ' ⟶ τ'') :
    val A ((tensor F G).mapComp f g).hom =
      val A (F.mapComp f g).hom + val A (G.mapComp f g).hom + c := by
  change (val A (F.map₂ (𝟙 (f ≫ g))) + val A (G.map₂ (𝟙 (f ≫ g)))) +
    ((val A (F.mapComp f g).hom + val A (G.mapComp f g).hom) + c) = _
  simp

variable (X x) in
@[simp] theorem val_identity_map₂ {τ τ' : X} {f g : τ ⟶ τ'} (η : f ⟶ g) :
    val A ((identity X x).map₂ η) = 0 := rfl

variable (X x) in
@[simp] theorem val_identity_mapId (τ : X) : val A ((identity X x).mapId τ).hom = 0 :=
  add_zero (0 : A)

variable (X x) in
@[simp] theorem val_identity_mapComp {τ τ' τ'' : X} (f : τ ⟶ τ') (g : τ' ⟶ τ'') :
    val A ((identity X x).mapComp f g).hom = 0 :=
  add_zero (0 : A)

variable {Y : Type v'} [Bicategory.{w', u'} Y] (R : Y ⥤ᵖ X)

theorem comp_tensor : R.comp (tensor F G) = tensor (R.comp F) (R.comp G) :=
  ext_of_val (fun _ => rfl) (fun _ => by simp; abel) fun _ _ => by simp; abel

variable (X Y x) in
theorem comp_identity : R.comp (identity X x) = identity Y x :=
  ext_of_val (fun _ => rfl) (fun _ => by simp) fun _ _ => by simp

end Values

section Axioms

variable {A : Type a} [AddCommGroup A] {c m p : A} {x₀ x₁ x₂ x₃ x₄ : (tripleDeloop c m p).Obj}
  {f₀₁ : (tripleDeloop c m p).Hom x₀ x₁} {f₁₂ : (tripleDeloop c m p).Hom x₁ x₂}
  {f₂₃ : (tripleDeloop c m p).Hom x₂ x₃} {f₃₄ : (tripleDeloop c m p).Hom x₃ x₄}
  {f₀₂ : (tripleDeloop c m p).Hom x₀ x₂} {f₁₃ : (tripleDeloop c m p).Hom x₁ x₃}
  {f₂₄ : (tripleDeloop c m p).Hom x₂ x₄} {f₀₃ : (tripleDeloop c m p).Hom x₀ x₃}
  {f₁₄ : (tripleDeloop c m p).Hom x₁ x₄} {f₀₄ : (tripleDeloop c m p).Hom x₀ x₄}
  {χ₀₁₂ : compObj (tripleDeloop c m p).comp f₀₁ f₁₂ ⟶ f₀₂}
  {χ₀₁₃ : compObj (tripleDeloop c m p).comp f₀₁ f₁₃ ⟶ f₀₃}
  {χ₀₁₄ : compObj (tripleDeloop c m p).comp f₀₁ f₁₄ ⟶ f₀₄}
  {χ₀₂₃ : compObj (tripleDeloop c m p).comp f₀₂ f₂₃ ⟶ f₀₃}
  {χ₀₂₄ : compObj (tripleDeloop c m p).comp f₀₂ f₂₄ ⟶ f₀₄}
  {χ₀₃₄ : compObj (tripleDeloop c m p).comp f₀₃ f₃₄ ⟶ f₀₄}
  {χ₁₂₃ : compObj (tripleDeloop c m p).comp f₁₂ f₂₃ ⟶ f₁₃}
  {χ₁₂₄ : compObj (tripleDeloop c m p).comp f₁₂ f₂₄ ⟶ f₁₄}
  {χ₁₃₄ : compObj (tripleDeloop c m p).comp f₁₃ f₃₄ ⟶ f₁₄}
  {χ₂₃₄ : compObj (tripleDeloop c m p).comp f₂₃ f₃₄ ⟶ f₂₄}

/-- In `B³A`, the equation of the axiom (HTA1) is one between the values of the five cells `ω`, the
pentagonator, the image `π` of that of the source, and the interchange. -/
theorem hta1Left_eq_hta1Right_iff (ω₀₁₂₃ : AssocCell χ₀₁₂ χ₀₂₃ χ₁₂₃ χ₀₁₃)
    (ω₀₁₂₄ : AssocCell χ₀₁₂ χ₀₂₄ χ₁₂₄ χ₀₁₄) (ω₀₁₃₄ : AssocCell χ₀₁₃ χ₀₃₄ χ₁₃₄ χ₀₁₄)
    (ω₀₂₃₄ : AssocCell χ₀₂₃ χ₀₃₄ χ₂₃₄ χ₀₂₄) (ω₁₂₃₄ : AssocCell χ₁₂₃ χ₁₃₄ χ₂₃₄ χ₁₂₄)
    (π : 𝟙 f₀₄ ≅ 𝟙 f₀₄) :
    hta1Left ω₀₁₂₃ ω₀₁₃₄ ω₁₂₃₄ = hta1Right ω₀₁₂₄ ω₀₂₃₄ π ↔
      val A ω₁₂₃₄.hom + val A ω₀₁₃₄.hom + val A ω₀₁₂₃.hom + val A π.hom =
        val A ω₀₁₂₄.hom + val A ω₀₂₃₄.hom + p + 2 • c := by
  unfold hta1Left hta1Right
  rw [← (show Function.Injective (val A) from fun _ _ h => h).eq_iff]
  simp [bicategoricalComp, compIso3, compNat, AlgebraicTricategory.idNat]
  rw [← sub_eq_zero, ← sub_eq_zero (b := _ + 2 • c)]
  refine iff_of_eq (congrArg (· = 0) ?_)
  abel

/-- In `B³A`, the two sides of the axiom (HTA2) are sums: of `γ` and the middle unit cell, and of
`ω`, `δ` and the image `μ` of the middle unit cell of the source. -/
theorem hta2Left_eq_hta2Right_iff {i : (tripleDeloop c m p).Hom x₁ x₁}
    {ι : idObj (tripleDeloop c m p).id x₁ ⟶ i}
    {χ₀₁₁ : compObj (tripleDeloop c m p).comp f₀₁ i ⟶ f₀₁}
    {χ₁₁₂ : compObj (tripleDeloop c m p).comp i f₁₂ ⟶ f₁₂}
    (ω : AssocCell χ₀₁₁ χ₀₁₂ χ₁₁₂ χ₀₁₂) (γ : LeftCell ι χ₁₁₂) (δ : RightCell ι χ₀₁₁)
    (μ : 𝟙 f₀₂ ≅ 𝟙 f₀₂) :
    hta2Left χ₀₁₂ γ = hta2Right ω δ μ ↔
      val A γ.hom + m = val A ω.hom + val A δ.hom + val A μ.hom := by
  unfold hta2Left hta2Right
  rw [← (show Function.Injective (val A) from fun _ _ h => h).eq_iff]
  simp [bicategoricalComp]
  rw [← sub_eq_zero, ← sub_eq_zero (b := _ + val A μ.hom)]
  refine iff_of_eq (congrArg (· = 0) ?_)
  abel

end Axioms

section Strings

variable {O : Type uO} {D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u}} {hD : IsSegal D} {A : Type a}
  [AddCommGroup A] {c m p : A} {obj : O → (tripleDeloop c m p).Obj}
  {hom : ∀ (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (_ : i ≤ j),
    D.obj (op s) ⥤ᵖ (tripleDeloop c m p).Hom (obj (s.vert i)) (obj (s.vert j))}
  {χ : ∀ (s : LabelledSimplex O) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k),
    Bicategory.Equivalence (tensor (hom s ij) (hom s jk)) (hom s (ij.trans jk))}
  {ι : ∀ (s : LabelledSimplex O) (i : Fin (s.len + 1)),
    Bicategory.Equivalence (identity _ (obj (s.vert i))) (hom s (le_refl i))}

/-- **In `B³A`, the axiom (HTA1) compares sums at each string**: that of three cells `ω`, and that
of the other two, the pentagonator `p` and the interchange `c`. The image of the pentagonator of the
source has the value `0`. -/
theorem hta1_iff
    {ω : ∀ (s : LabelledSimplex O) {i j k l : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
      (kl : k ≤ l) (τ : D.obj (op s)), AssocCell (𝒯 := tripleDeloop c m p) ((χ s ij jk).hom.app τ)
        ((χ s (ij.trans jk) kl).hom.app τ) ((χ s jk kl).hom.app τ)
        ((χ s ij (jk.trans kl)).hom.app τ)} :
    HTA1 hD hom χ ω ↔ ∀ (s : LabelledSimplex O) {i j k l n : Fin (s.len + 1)} (ij : i ≤ j)
      (jk : j ≤ k) (kl : k ≤ l) (ln : l ≤ n) (τ : D.obj (op s)),
        val A (ω s jk kl ln τ).hom + val A (ω s ij (jk.trans kl) ln τ).hom +
            val A (ω s ij jk kl τ).hom =
          val A (ω s ij jk (kl.trans ln) τ).hom + val A (ω s (ij.trans jk) kl ln τ).hom + p +
            2 • c := by
  rw [hta1_iff_forall]
  exact ⟨fun h s _ _ _ _ _ ij jk kl ln τ => (add_zero _).symm.trans
      ((hta1Left_eq_hta1Right_iff _ _ _ _ _ _).1 (h s ij jk kl ln τ)),
    fun h s _ _ _ _ _ ij jk kl ln τ => (hta1Left_eq_hta1Right_iff _ _ _ _ _ _).2
      ((add_zero _).trans (h s ij jk kl ln τ))⟩

/-- **In `B³A`, the axiom (HTA2) compares sums at each string**: that of `γ` and the middle unit
cell `m`, and that of `ω` and `δ`. The image of the middle unit cell of the source has the value
`0`. -/
theorem hta2_iff
    {ω : ∀ (s : LabelledSimplex O) {i j k l : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
      (kl : k ≤ l) (τ : D.obj (op s)), AssocCell (𝒯 := tripleDeloop c m p) ((χ s ij jk).hom.app τ)
        ((χ s (ij.trans jk) kl).hom.app τ) ((χ s jk kl).hom.app τ)
        ((χ s ij (jk.trans kl)).hom.app τ)}
    {γ : ∀ (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (ij : i ≤ j) (τ : D.obj (op s)),
      LeftCell (𝒯 := tripleDeloop c m p) ((ι s i).hom.app τ) ((χ s (le_refl i) ij).hom.app τ)}
    {δ : ∀ (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (ij : i ≤ j) (τ : D.obj (op s)),
      RightCell (𝒯 := tripleDeloop c m p) ((ι s j).hom.app τ) ((χ s ij (le_refl j)).hom.app τ)} :
    HTA2 hD hom χ ι ω γ δ ↔ ∀ (s : LabelledSimplex O) {i j k : Fin (s.len + 1)} (ij : i ≤ j)
      (jk : j ≤ k) (τ : D.obj (op s)), val A (γ s jk τ).hom + m =
        val A (ω s ij (le_refl j) jk τ).hom + val A (δ s ij τ).hom := by
  rw [hta2_iff_forall]
  exact ⟨fun h s _ _ _ ij jk τ =>
      ((hta2Left_eq_hta2Right_iff _ _ _ _).1 (h s ij jk τ)).trans (add_zero _),
    fun h s _ _ _ ij jk τ =>
      (hta2Left_eq_hta2Right_iff _ _ _ _).2 ((h s ij jk τ).trans (add_zero _).symm)⟩

end Strings

section Cochains

variable {O : Type uO} (D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u}) (A : Type a) [AddCommGroup A]

/-- The values in `A` of a strict trifunctor to `B³A`. -/
structure Cochain where
  /-- The values of the 3-morphisms. -/
  cell (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (ij : i ≤ j) : CellMap (D.obj (op s)) A
  cell_restrict (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    {i j : Fin (m + 1)} (ij : i ≤ j) :
    (restrict D s θ).comp (cell ⟨m, s.vert ∘ θ⟩ ij).toPseudofunctor =
      (cell s (θ.monotone ij)).toPseudofunctor
  cell_self (s : LabelledSimplex O) (i : Fin (s.len + 1)) {τ τ' : D.obj (op s)} {f g : τ ⟶ τ'}
    (η : f ⟶ g) : (cell s (le_refl i)).toFun η = 0
  cell_comp (s : LabelledSimplex O) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
    {τ τ' : D.obj (op s)} {f g : τ ⟶ τ'} (η : f ⟶ g) :
    (cell s ij).toFun η + (cell s jk).toFun η = (cell s (ij.trans jk)).toFun η
  /-- The values of `ω`. -/
  ω (s : LabelledSimplex O) {i j k l : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l)
    (τ : D.obj (op s)) : A
  ω_naturality (s : LabelledSimplex O) {i j k l : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
    (kl : k ≤ l) {τ τ' : D.obj (op s)} (g : τ ⟶ τ') : ω s ij jk kl τ' = ω s ij jk kl τ
  ω_restrict (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    {i j k l : Fin (m + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) (τ : D.obj (op s)) :
    ω ⟨m, s.vert ∘ θ⟩ ij jk kl ((restrict D s θ).obj τ) =
      ω s (θ.monotone ij) (θ.monotone jk) (θ.monotone kl) τ
  /-- The values of `γ`. -/
  γ (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (ij : i ≤ j) (τ : D.obj (op s)) : A
  γ_naturality (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (ij : i ≤ j) {τ τ' : D.obj (op s)}
    (g : τ ⟶ τ') : γ s ij τ' = γ s ij τ
  γ_restrict (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    {i j : Fin (m + 1)} (ij : i ≤ j) (τ : D.obj (op s)) :
    γ ⟨m, s.vert ∘ θ⟩ ij ((restrict D s θ).obj τ) = γ s (θ.monotone ij) τ
  /-- The values of `δ`. -/
  δ (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (ij : i ≤ j) (τ : D.obj (op s)) : A
  δ_naturality (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (ij : i ≤ j) {τ τ' : D.obj (op s)}
    (g : τ ⟶ τ') : δ s ij τ' = δ s ij τ
  δ_restrict (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    {i j : Fin (m + 1)} (ij : i ≤ j) (τ : D.obj (op s)) :
    δ ⟨m, s.vert ∘ θ⟩ ij ((restrict D s θ).obj τ) = δ s (θ.monotone ij) τ
  hta1 (s : LabelledSimplex O) {i j k l m : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l)
    (lm : l ≤ m) (τ : D.obj (op s)) :
    ω s jk kl lm τ + ω s ij (jk.trans kl) lm τ + ω s ij jk kl τ =
      ω s ij jk (kl.trans lm) τ + ω s (ij.trans jk) kl lm τ
  hta2 (s : LabelledSimplex O) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
    (τ : D.obj (op s)) : γ s jk τ = ω s ij (le_refl j) jk τ + δ s ij τ

variable {D A}

/-- The strict trifunctor with given values. -/
def Cochain.toTrifunctor (hD : IsSegal D) (x : Cochain D A) :
    Trifunctor D (tripleDeloop (0 : A) 0 0) where
  segal := hD
  obj _ := ⟨⟩
  hom s _ _ ij := (x.cell s ij).toPseudofunctor
  hom_restrict := x.cell_restrict
  χ s _ _ _ ij jk := DoubleDeloop.equiv (fun _ => 0)
    (fun η => by simp [x.cell_comp s ij jk η]) (fun _ => by simp) (fun f g => by simp) 0
  χ_restrict s _ θ _ _ _ ij jk := equivalence_heq_of_val ((comp_tensor _ _ _).trans
    (congrArg₂ tensor (x.cell_restrict s θ ij) (x.cell_restrict s θ jk))) (x.cell_restrict s θ _)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  ι s i := DoubleDeloop.equiv (fun _ => 0) (fun η => by simp [x.cell_self s i η])
    (fun _ => by simp) (fun f g => by simp) 0
  ι_restrict s _ θ i := equivalence_heq_of_val (comp_identity _ _ _ _) (x.cell_restrict s θ _)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  ω s _ _ _ _ ij jk kl τ := isoOf (x.ω s ij jk kl τ)
  ω_naturality s _ _ _ _ ij jk kl _ _ g := val_injective (by
    simp [x.ω_naturality s ij jk kl g, compNat, AlgebraicTricategory.idNat, pasteNat])
  ω_restrict s _ θ _ _ _ _ ij jk kl τ := isoOf_heq (x.ω_restrict s θ ij jk kl τ)
  γ s _ _ ij τ := isoOf (x.γ s ij τ)
  γ_naturality s _ _ ij _ _ g := val_injective (by
    simp [x.γ_naturality s ij g, compNat, AlgebraicTricategory.idNat, pasteNat]
    exact neg_zero)
  γ_restrict s _ θ _ _ ij τ := isoOf_heq (x.γ_restrict s θ ij τ)
  δ s _ _ ij τ := isoOf (x.δ s ij τ)
  δ_naturality s _ _ ij _ _ g := val_injective (by
    simp [x.δ_naturality s ij g, compNat, AlgebraicTricategory.idNat, pasteNat]
    exact neg_zero)
  δ_restrict s _ θ _ _ ij τ := isoOf_heq (x.δ_restrict s θ ij τ)
  hta1 := hta1_iff.2 fun s _ _ _ _ _ ij jk kl lm τ => by simp [x.hta1 s ij jk kl lm τ]
  hta2 := hta2_iff.2 fun s _ _ _ ij jk τ => by simp [x.hta2 s ij jk τ]

end Cochains

section Naturality

variable {O : Type uO} {D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u}} {A : Type a} [AddCommGroup A]

/-- If `χ` and `ι` are strict, the cells `ω`, `γ` and `δ` have the same values at the two ends of a
1-morphism. -/
theorem eq_of_strict (E : Trifunctor D (tripleDeloop (0 : A) 0 0))
    (hχ : ∀ (s : LabelledSimplex O) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
      {τ τ' : D.obj (op s)} (g : τ ⟶ τ'), val A ((E.χ s ij jk).hom.naturality g).hom = 0)
    (hι : ∀ (s : LabelledSimplex O) (i : Fin (s.len + 1)) {τ τ' : D.obj (op s)} (g : τ ⟶ τ'),
      val A ((E.ι s i).hom.naturality g).hom = 0)
    {s : LabelledSimplex O} {i j k l : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l)
    {τ τ' : D.obj (op s)} (g : τ ⟶ τ') :
    val A (E.ω s ij jk kl τ).hom = val A (E.ω s ij jk kl τ').hom ∧
      val A (E.γ s ij τ).hom = val A (E.γ s ij τ').hom ∧
        val A (E.δ s ij τ).hom = val A (E.δ s ij τ').hom := by
  have h₁ := congrArg (val A) (E.ω_naturality s ij jk kl g)
  have h₂ := congrArg (val A) (E.γ_naturality s ij g)
  have h₃ := congrArg (val A) (E.δ_naturality s ij g)
  simp [compNat, AlgebraicTricategory.idNat, pasteNat, hχ, hι] at h₁ h₂ h₃
  have h (x : A) : x + -0 = x := by simp
  exact ⟨h₁.symm, h₂.symm.trans (h _), h₃.symm.trans (h _)⟩

end Naturality

section Constant

variable {O : Type uO} (D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u}) {A : Type a} [AddCommGroup A]

theorem comp_zero {X : Type u} [Bicategory.{w, v} X] {Y : Type u'} [Bicategory.{w', v'} Y]
    (R : X ⥤ᵖ Y) : R.comp (0 : CellMap Y A).toPseudofunctor = (0 : CellMap X A).toPseudofunctor :=
  ext_of_val (fun _ => rfl) (fun _ => by simp; rfl) fun _ _ => by simp; rfl

theorem toFun_zero {X : Type u} [Bicategory.{w, v} X] {x y : X} {f g : x ⟶ y} (η : f ⟶ g) :
    (0 : CellMap X A).toFun η = 0 := rfl

/-- The constant trifunctor to `B³A`, for any pentagonator, middle unit cells and interchange. -/
def constant (hD : IsSegal D) (c m p : A) : Trifunctor D (tripleDeloop c m p) where
  segal := hD
  obj _ := ⟨⟩
  hom s _ _ _ := (0 : CellMap (D.obj (op s)) A).toPseudofunctor
  hom_restrict _ _ _ _ _ _ := comp_zero _
  χ _ _ _ _ _ _ := DoubleDeloop.equiv (fun _ => -c) (fun _ => by simp [toFun_zero])
    (fun _ => by simp) (fun _ _ => by simp) 0
  χ_restrict _ _ _ _ _ _ _ _ := equivalence_heq_of_val
    ((comp_tensor _ _ _).trans (congrArg₂ tensor (comp_zero _) (comp_zero _))) (comp_zero _)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  ι _ _ := DoubleDeloop.equiv (fun _ => 0) (fun _ => by simp [toFun_zero]) (fun _ => by simp)
    (fun _ _ => by simp) 0
  ι_restrict _ _ _ _ := equivalence_heq_of_val (comp_identity _ _ _ _) (comp_zero _)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  ω _ _ _ _ _ _ _ _ _ := isoOf (p + 2 • c)
  ω_naturality _ _ _ _ _ _ _ _ _ _ _ := val_injective (by
    simp [compNat, AlgebraicTricategory.idNat, pasteNat]
    abel)
  ω_restrict _ _ _ _ _ _ _ _ _ _ _ := isoOf_heq rfl
  γ _ _ _ _ _ := isoOf (p + 2 • c - m)
  γ_naturality _ _ _ _ _ _ _ := val_injective (by
    simp [compNat, AlgebraicTricategory.idNat, pasteNat]
    exact add_comm _ _)
  γ_restrict _ _ _ _ _ _ _ := isoOf_heq rfl
  δ _ _ _ _ _ := isoOf 0
  δ_naturality _ _ _ _ _ _ _ := val_injective (by
    simp [compNat, AlgebraicTricategory.idNat, pasteNat]
    rfl)
  δ_restrict _ _ _ _ _ _ _ := isoOf_heq rfl
  hta1 := hta1_iff.2 fun _ _ _ _ _ _ _ _ _ _ _ => by simp; abel
  hta2 := hta2_iff.2 fun _ _ _ _ _ _ _ => by simp

/-- **A strict homomorphism preserves the pentagonator**: if the cells `ω` are trivial, the axiom
(HTA1) says that the one of the target is an identity, as that of the source. -/
theorem hta1_zero_iff [Nonempty O] (hD : IsSegal D) (m p : A) :
    HTA1 hD (constant D hD 0 m p).hom (constant D hD 0 m p).χ (fun _ _ _ _ _ _ _ _ _ => isoOf 0) ↔
      p = 0 := by
  rw [hta1_iff]
  refine ⟨fun h => ?_, fun h _ _ _ _ _ _ _ _ _ _ _ => by simp [h]⟩
  obtain ⟨τ, -⟩ := (hD ⟨0, fun _ => Classical.arbitrary O⟩).2 fun i => i.elim0
  simpa using (h _ (le_refl 0) (le_refl 0) (le_refl 0) (le_refl 0) τ).symm

/-- The axiom (HTA2) for the constant trifunctor, with any values of the cells `ω`, `γ` and `δ`. -/
theorem hta2_val_iff [Nonempty O] (hD : IsSegal D) (c m p x y z : A) :
    HTA2 hD (constant D hD c m p).hom (constant D hD c m p).χ (constant D hD c m p).ι
      (fun _ _ _ _ _ _ _ _ _ => isoOf x) (fun _ _ _ _ _ => isoOf y) (fun _ _ _ _ _ => isoOf z) ↔
        y + m = x + z := by
  rw [hta2_iff]
  refine ⟨fun h => ?_, fun h _ _ _ _ _ _ _ => h⟩
  obtain ⟨τ, -⟩ := (hD ⟨0, fun _ => Classical.arbitrary O⟩).2 fun i => i.elim0
  exact h _ (le_refl 0) (le_refl 0) τ

/-- **A strict homomorphism preserves the middle unit cells**: if the cells `ω`, `γ` and `δ` are
trivial, the axiom (HTA2) says that those of the target are identities, as those of the source. -/
theorem hta2_zero_iff [Nonempty O] (hD : IsSegal D) (c m p : A) :
    HTA2 hD (constant D hD c m p).hom (constant D hD c m p).χ (constant D hD c m p).ι
      (fun _ _ _ _ _ _ _ _ _ => isoOf 0) (fun _ _ _ _ _ => isoOf 0) (fun _ _ _ _ _ => isoOf 0) ↔
        m = 0 :=
  (hta2_val_iff D hD c m p 0 0 0).trans (by simp)

/-- **The source is a tricategory**: in a simplicial set with trifunctors, the simplices are the
strings of 1-simplices, as in the nerve of a monoid. -/
theorem nonempty_trifunctor_iff {X : SSet.{u}} {c m p : A} :
    Nonempty (Trifunctor (diagram X) (tripleDeloop c m p)) ↔
      ∀ n, Function.Bijective fun (x : X _⦋n⦌) (i : Fin n) =>
        X.map (SimplexCategory.mkOfSucc i).op x :=
  ⟨fun ⟨E⟩ => isSegal_diagram_iff.1 E.segal, fun h => ⟨constant _ (isSegal_diagram h) c m p⟩⟩

end Constant

section Three

variable {X : SSet.{u}} {A : Type a} [AddCommGroup A]
  (E : Trifunctor (diagram X) (tripleDeloop (0 : A) 0 0))

/-- The value of `ω` on a 3-simplex. -/
def valueω (x : X _⦋3⦌) : A :=
  val A (E.ω ⟨3, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (k := 2) (l := 3) (by decide) (by decide)
    (by decide) ⟨⟨x⟩⟩).hom

/-- The value of `γ` on a 1-simplex. -/
def valueγ (x : X _⦋1⦌) : A :=
  val A (E.γ ⟨1, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (Fin.zero_le 1) ⟨⟨x⟩⟩).hom

/-- The value of `δ` on a 1-simplex. -/
def valueδ (x : X _⦋1⦌) : A :=
  val A (E.δ ⟨1, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (Fin.zero_le 1) ⟨⟨x⟩⟩).hom

variable {n : ℕ} (x : X _⦋n⦌) {i j k l : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l)

theorem valueω_face : valueω E (face x (four ij jk kl)) =
    val A (E.ω ⟨n, fun _ => ⟨⟩⟩ ij jk kl ⟨⟨x⟩⟩).hom :=
  val_of_heq (E.ω_restrict ⟨n, fun _ => ⟨⟩⟩ (four ij jk kl) (i := 0) (j := 1) (k := 2) (l := 3)
    (by decide) (by decide) (by decide) ⟨⟨x⟩⟩)

theorem valueγ_face :
    valueγ E (face x (two ij)) = val A (E.γ ⟨n, fun _ => ⟨⟩⟩ ij ⟨⟨x⟩⟩).hom :=
  val_of_heq (E.γ_restrict ⟨n, fun _ => ⟨⟩⟩ (two ij) (i := 0) (j := 1) (Fin.zero_le 1) ⟨⟨x⟩⟩)

theorem valueδ_face :
    valueδ E (face x (two ij)) = val A (E.δ ⟨n, fun _ => ⟨⟩⟩ ij ⟨⟨x⟩⟩).hom :=
  val_of_heq (E.δ_restrict ⟨n, fun _ => ⟨⟩⟩ (two ij) (i := 0) (j := 1) (Fin.zero_le 1) ⟨⟨x⟩⟩)

/-- The trifunctors from a simplicial set to `B³A` are the 3-cocycles, with unit cells. -/
theorem exists_trifunctor_three_iff (hX : IsSegal (diagram X)) {φ : X _⦋3⦌ → A}
    {γ δ : X _⦋1⦌ → A} :
    (∃ E : Trifunctor (diagram X) (tripleDeloop (0 : A) 0 0),
      valueω E = φ ∧ valueγ E = γ ∧ valueδ E = δ) ↔
      (∀ x : X _⦋4⦌, ∑ t : Fin 5, (-1) ^ (t : ℕ) • φ (X.δ t x) = 0) ∧
        ∀ x : X _⦋2⦌, γ (X.δ 0 x) = φ (X.σ 1 x) + δ (X.δ 2 x) := by
  rw [three_iff, three_unit_iff]
  constructor
  · rintro ⟨E, rfl, rfl, rfl⟩
    constructor
    · intro n x i j k l m ij jk kl lm
      simpa [valueω_face] using
        hta1_iff.1 E.hta1 ⟨n, fun _ => ⟨⟩⟩ ij jk kl lm ⟨⟨x⟩⟩
    · intro n x i j k ij jk
      simpa [valueω_face, valueγ_face, valueδ_face] using
        hta2_iff.1 E.hta2 ⟨n, fun _ => ⟨⟩⟩ ij jk ⟨⟨x⟩⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨Cochain.toTrifunctor hX
      { cell _ _ _ _ := 0
        cell_restrict _ _ _ _ _ _ :=
          ext_of_val (fun _ => rfl) (fun _ => by simp; rfl) fun _ _ => by simp; rfl
        cell_self _ _ _ _ _ _ _ := rfl
        cell_comp _ _ _ _ _ _ _ _ _ _ _ := add_zero 0
        ω s _ _ _ _ ij jk kl τ := φ (face τ.as.as (four ij jk kl))
        ω_naturality s _ _ _ _ ij jk kl _ _ g := by rw [eq_of_hom g]
        ω_restrict s _ θ _ _ _ _ ij jk kl τ := congrArg φ (face_four ij jk kl τ.as.as θ)
        γ s _ _ ij τ := γ (face τ.as.as (two ij))
        γ_naturality s _ _ ij _ _ g := by rw [eq_of_hom g]
        γ_restrict s _ θ _ _ ij τ := congrArg γ (face_two ij τ.as.as θ)
        δ s _ _ ij τ := δ (face τ.as.as (two ij))
        δ_naturality s _ _ ij _ _ g := by rw [eq_of_hom g]
        δ_restrict s _ θ _ _ ij τ := congrArg δ (face_two ij τ.as.as θ)
        hta1 s _ _ _ _ _ ij jk kl lm τ := h₁ τ.as.as ij jk kl lm
        hta2 s _ _ _ ij jk τ := h₂ τ.as.as ij jk },
      funext fun x => congrArg φ (face_self x _ fun t => by fin_cases t <;> rfl),
      funext fun x => congrArg γ (face_self x _ fun t => by fin_cases t <;> rfl),
      funext fun x => congrArg δ (face_self x _ fun t => by fin_cases t <;> rfl)⟩

end Three

section Group

/-- **From a monoid to `B³A`, the axiom (HTA1) is the cocycle condition**, up to the pentagonator
`p` and the interchange `c`. -/
theorem hta1_monoid_iff {S : Type u} [Monoid S] {A : Type a} [AddCommGroup A] (c m p : A)
    (φ : S → S → S → A) :
    HTA1 (isSegal_monoidNerve S) (constant _ (isSegal_monoidNerve S) c m p).hom
        (constant _ (isSegal_monoidNerve S) c m p).χ (fun _ _ _ _ _ ij jk kl x =>
          isoOf (φ (edge x.as.as ij) (edge x.as.as jk) (edge x.as.as kl))) ↔
      ∀ g h k l, φ h k l + φ g (h * k) l + φ g h k =
        φ g h (k * l) + φ (g * h) k l + p + 2 • c := by
  rw [hta1_iff]
  refine ⟨fun H g h k l => ?_, fun H _ _ _ _ _ _ ij jk kl ln x => ?_⟩
  · exact H ⟨4, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (k := 2) (l := 3) (n := 4) (by decide) (by decide)
      (by decide) (by decide) ⟨⟨string₄ g h k l⟩⟩
  · have := H (edge x.as.as ij) (edge x.as.as jk) (edge x.as.as kl) (edge x.as.as ln)
    simp only [edge_mul_edge] at this
    exact this

/-- The products of three elements of `ℤ/2` satisfy the axiom (HTA1). -/
theorem hta1_mul :
    let E := constant _ (isSegal_monoidNerve (Multiplicative (ZMod 2))) (0 : ZMod 2) 0 0
    HTA1 E.segal E.hom E.χ fun _ _ _ _ _ ij jk kl x =>
      isoOf ((edge x.as.as ij).toAdd * (edge x.as.as jk).toAdd * (edge x.as.as kl).toAdd) :=
  (hta1_monoid_iff (S := Multiplicative (ZMod 2)) 0 0 0
    fun g h k => g.toAdd * h.toAdd * k.toAdd).2 (by decide)

/-- The products of the first and the last of three elements do not satisfy the axiom (HTA1). -/
theorem not_hta1_mul :
    let E := constant _ (isSegal_monoidNerve (Multiplicative (ZMod 2))) (0 : ZMod 2) 0 0
    ¬ HTA1 E.segal E.hom E.χ fun _ _ _ _ _ ij _ kl x =>
      isoOf ((edge x.as.as ij).toAdd * (edge x.as.as kl).toAdd) := fun h =>
  absurd ((hta1_monoid_iff (S := Multiplicative (ZMod 2)) 0 0 0
    fun g _ k => g.toAdd * k.toAdd).1 h) (by decide)

/-- The trifunctors from a monoid to `B³A` are the 3-cocycles of the monoid, with unit cells. -/
theorem exists_trifunctor_monoid_iff {S : Type u} [Monoid S] {A : Type a} [AddCommGroup A]
    {φ : S → S → S → A} {γ δ : S → A} :
    (∃ E : Trifunctor (diagram (monoidNerve S)) (tripleDeloop (0 : A) 0 0),
      (∀ g h k, valueω E (string₃ g h k) = φ g h k) ∧ (∀ g, valueγ E (string₁ g) = γ g) ∧
        ∀ g, valueδ E (string₁ g) = δ g) ↔
      (∀ g h k l, φ h k l + φ g (h * k) l + φ g h k = φ g h (k * l) + φ (g * h) k l) ∧
        ∀ g h, γ h = φ g 1 h + δ g := by
  have h (φ : (monoidNerve S) _⦋3⦌ → A) (γ δ : (monoidNerve S) _⦋1⦌ → A) :=
    exists_trifunctor_three_iff (isSegal_monoidNerve S) (φ := φ) (γ := γ) (δ := δ)
  simp only [three_iff, three_unit_iff, face_four_eq, face_two_eq] at h
  constructor
  · rintro ⟨E, h₁, h₂, h₃⟩
    have h := (h _ _ _).1 ⟨E, rfl, rfl, rfl⟩
    simp only [h₁, h₂, h₃] at h
    exact ⟨fun g h' k l => h.1 (string₄ g h' k l) (i := 0) (j := 1) (k := 2) (l := 3) (m := 4)
      (by decide) (by decide) (by decide) (by decide), fun g h' =>
        h.2 (string₂ g h') (i := 0) (j := 1) (k := 2) (by decide) (by decide)⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨E, hω, hγ, hδ⟩ := (h (fun x => φ (edge x (i := 0) (j := 1) (by decide))
      (edge x (i := 1) (j := 2) (by decide)) (edge x (i := 2) (j := 3) (by decide)))
      (fun x => γ (edge x (i := 0) (j := 1) (by decide)))
      (fun x => δ (edge x (i := 0) (j := 1) (by decide)))).2
      ⟨fun x i j k l m ij jk kl lm => by
        have := h₁ (edge x ij) (edge x jk) (edge x kl) (edge x lm)
        simp only [edge_mul_edge] at this
        exact this, fun x i j k ij jk => by
        have := h₂ (edge x ij) (edge x jk)
        rw [← edge_self x j] at this
        exact this⟩
    exact ⟨E, fun g h k => congrFun hω _, fun g => congrFun hγ _, fun g => congrFun hδ _⟩

/-- **On a monoid, the axiom (HTA2) in `B³A` is an equation for two elements**, between the unit
cells `γ` and `δ`, the middle unit cell `m` of the target and the values of `ω` with `1` in the
middle. -/
theorem hta2_monoid_iff {S : Type u} [Monoid S] {A : Type a} [AddCommGroup A] {c m p : A}
    {φ : S → S → S → A} {γ δ : S → A} :
    HTA2 (isSegal_monoidNerve S) (constant _ (isSegal_monoidNerve S) c m p).hom
      (constant _ (isSegal_monoidNerve S) c m p).χ (constant _ (isSegal_monoidNerve S) c m p).ι
      (fun _ _ _ _ _ ij jk kl x =>
        isoOf (φ (edge x.as.as ij) (edge x.as.as jk) (edge x.as.as kl)))
      (fun _ _ _ ij x => isoOf (γ (edge x.as.as ij)))
      (fun _ _ _ ij x => isoOf (δ (edge x.as.as ij))) ↔ ∀ g h, γ h + m = φ g 1 h + δ g := by
  refine hta2_iff.trans ⟨fun H g h => ?_, fun H _ _ j _ ij jk x => ?_⟩
  · exact H ⟨2, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (k := 2) (by decide) (by decide) ⟨⟨string₂ g h⟩⟩
  · have := H (edge x.as.as ij) (edge x.as.as jk)
    rw [← edge_self x.as.as j] at this
    exact this

/-- **The generator of `H³(ℤ/2, ℤ/2)` is a trifunctor** from the group of two elements. -/
theorem exists_trifunctor_two :
    ∃ E : Trifunctor (diagram (monoidNerve (Multiplicative (ZMod 2))))
      (tripleDeloop (0 : ZMod 2) 0 0), ∀ g h k,
        valueω E (string₃ g h k) = g.toAdd * h.toAdd * k.toAdd := by
  obtain ⟨E, hE, -⟩ := (exists_trifunctor_monoid_iff
    (φ := fun g h k : Multiplicative (ZMod 2) => g.toAdd * h.toAdd * k.toAdd)
    (γ := fun _ => 0) (δ := fun _ => 0)).2 ⟨by decide, by decide⟩
  exact ⟨E, hE⟩

/-- The product of the first and the last of three elements is not a cocycle, so no trifunctor has
it as `ω`. -/
theorem not_exists_trifunctor_two :
    ¬ ∃ E : Trifunctor (diagram (monoidNerve (Multiplicative (ZMod 2))))
      (tripleDeloop (0 : ZMod 2) 0 0), ∀ g h k,
        valueω E (string₃ g h k) = g.toAdd * k.toAdd := fun ⟨_, hE⟩ =>
  absurd ((exists_trifunctor_monoid_iff.1 ⟨_, hE, fun _ => rfl, fun _ => rfl⟩).1
    (.ofAdd 1) (.ofAdd 1) (.ofAdd 1) (.ofAdd 1)) (by decide)

end Group

section Bicategories

variable {A : Type u} [Bicategory.{w, v} A] {B : Type u'} [Bicategory.{w', v'} B]

/-- **A pseudofunctor of bicategories is a trifunctor**, also if neither of them is strict. -/
theorem exists_trifunctor_pseudofunctor (Φ : A ⥤ᵖ B) :
    ∃ E : Trifunctor (bicategoryNerve A ⋙ locallyDiscrete) (ofBicategory B),
      ∀ {a b : A} (f : a ⟶ b), ((E.hom (.pair a b) (Fin.zero_le (1 : Fin 2))).obj
        ⟨NerveSimplex.ofHom (v := ![a, b]) f⟩).as ≍ Φ.map f :=
  ⟨ofPseudofunctor Φ, fun _ => HEq.rfl⟩

end Bicategories

section Additive

variable {M : Type b} [AddCommGroup M] {A : Type a} [AddCommGroup A]

/-- An additive map as a trifunctor of triple deloopings. -/
def ofAddMonoidHom (f : M →+ A) : Trifunctor (tripleNerve M) (tripleDeloop (0 : A) 0 0) :=
  Cochain.toTrifunctor (isSegal_tripleNerve M)
    { cell s i j _ := cellMap (f.comp
        ((Pi.evalAddMonoidHom _ j).comp ((Pi.evalAddMonoidHom _ i).comp (strings M s.len).subtype)))
      cell_restrict _ _ _ _ _ _ := ext_of_val (fun _ => rfl)
        (fun _ => (add_zero _).trans (map_zero f)) fun _ _ => (add_zero _).trans (map_zero f)
      cell_self s i _ _ _ _ η := (congrArg f
        (add_eq_left.1 ((val (strings M s.len) η).2 i i i))).trans (map_zero f)
      cell_comp s i j k _ _ _ _ _ _ η :=
        (map_add f _ _).symm.trans (congrArg f ((val (strings M s.len) η).2 i j k))
      ω _ _ _ _ _ _ _ _ _ := 0
      ω_naturality _ _ _ _ _ _ _ _ _ _ _ := rfl
      ω_restrict _ _ _ _ _ _ _ _ _ _ _ := rfl
      γ _ _ _ _ _ := 0
      γ_naturality _ _ _ _ _ _ _ := rfl
      γ_restrict _ _ _ _ _ _ _ := rfl
      δ _ _ _ _ _ := 0
      δ_naturality _ _ _ _ _ _ _ := rfl
      δ_restrict _ _ _ _ _ _ _ := rfl
      hta1 _ _ _ _ _ _ _ _ _ _ _ := by simp
      hta2 _ _ _ _ _ _ _ := by simp }

end Additive

section Monoidal

variable {B : Type u} [Bicategory.{w, v} B] {M : MonoidalBicategory B} {T : Type a}
  {S : Submonoid (Function.End T)} {f : S → B}

/-- The trifunctors from a monoid to a monoidal bicategory `M`, each as a tricategory with one
object, are the monoidal homomorphisms to `M`. -/
theorem exists_trifunctor_monoidal_iff :
    (∃ E : Trifunctor (diagram (monoidNerve S)) (indiscreteTricategory PUnit.{b + 1} M), ∀ g,
      (E.hom ⟨1, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (Fin.zero_le 1)).obj ⟨⟨string₁ g⟩⟩ = f g) ↔
      ∃ H : MonoidalHomomorphism (monoidBicategory S) M, H.toPseudofunctor = ofFun f := by
  constructor
  · rintro ⟨E, hE⟩
    obtain ⟨a, ha⟩ := exists_monoidAction E
    exact (exists_monoidAction_iff _).1 ⟨a, funext fun g => (ha g).trans (hE g)⟩
  · intro h
    obtain ⟨a, ha⟩ := (exists_monoidAction_iff (M := M) (ι := PUnit) ⟨⟩).2 h
    exact ⟨a.toTrifunctor, fun g => congrFun ha g⟩

variable (p : (indiscreteTricategory PUnit.{b + 1} M).Obj)
  (χ : Bicategory.Equivalence (((ofFun f).prod (ofFun f)).comp M.tensor)
    ((monoidBicategory S).tensor.comp (ofFun f)))
  (i : Bicategory.Equivalence M.tensorUnit.unit (f 1))
  (ω : ∀ x y z, TensorComparison.AssocCell χ.hom x y z)
  (γ : ∀ x, TensorComparison.LeftUnitCell (U := (monoidBicategory S).tensorUnit)
    (U' := M.tensorUnit) χ.hom i.hom x)
  (δ : ∀ x, TensorComparison.RightUnitCell (U := (monoidBicategory S).tensorUnit)
    (U' := M.tensorUnit) χ.hom i.hom x)

/-- **With one object, the axiom (HTA1) is that of a monoidal homomorphism**, here from a monoid
`S`. The data of a homomorphism are those of a trifunctor from the nerve of `S`. -/
theorem tensorComparison_hta1_iff :
    let a := actionData p χ i ω γ δ
    TensorComparison.HTA1 χ.hom ω (monoidBicategory S).pentagonator M.pentagonator ↔
      HTA1 (isSegal_monoidNerve S) (obj := fun _ => p) (fun s _ _ ij => a.value s ij)
        (fun s _ _ _ ij jk => a.valueComp s ij jk)
        (fun _ _ _ _ _ ij jk kl x => a.ω (edge_mul_edge x.as.as ij jk)
          (edge_mul_edge x.as.as (ij.trans jk) kl) (edge_mul_edge x.as.as jk kl)
          (edge_mul_edge x.as.as ij (jk.trans kl))) :=
  (hta1_iff_actionData p χ i ω γ δ).trans (actionData p χ i ω γ δ).hta1_iff.symm

/-- **With one object, the axiom (HTA2) is that of a monoidal homomorphism**, here from a monoid
`S`. The data of a homomorphism are those of a trifunctor from the nerve of `S`. -/
theorem tensorComparison_hta2_iff :
    let a := actionData p χ i ω γ δ
    TensorComparison.HTA2 χ.hom i.hom ω γ δ (monoidBicategory S).twoUnitors M.twoUnitors ↔
      HTA2 (isSegal_monoidNerve S) (obj := fun _ => p) (fun s _ _ ij => a.value s ij)
        (fun s _ _ _ ij jk => a.valueComp s ij jk) (fun s j => a.valueId s j)
        (fun _ _ _ _ _ ij jk kl x => a.ω (edge_mul_edge x.as.as ij jk)
          (edge_mul_edge x.as.as (ij.trans jk) kl) (edge_mul_edge x.as.as jk kl)
          (edge_mul_edge x.as.as ij (jk.trans kl)))
        (fun _ j _ jk x => a.γ (edge_self x.as.as j) (edge_mul_edge x.as.as (le_refl j) jk))
        (fun _ _ j ij x => a.δ (edge_self x.as.as j) (edge_mul_edge x.as.as ij (le_refl j))) :=
  (hta2_iff_actionData p χ i ω γ δ).trans (actionData p χ i ω γ δ).hta2_iff.symm

end Monoidal

section SegalForm

open RefinedNotions.SegalForm

/-- **A Segal diagram with one object is a monoidal bicategory** `C`: there is an equivalence from
the diagram to it. -/
theorem exists_monoidalBicategory {D : (LabelledSimplex PUnit.{1})ᵒᵖ ⥤ Bicat.{w, v, u}}
    (hD : IsSegal D) : ∃ (B : Type u) (_ : Bicategory.{w, v} B) (C : MonoidalBicategory B)
      (E : Trifunctor D (indiscreteTricategory PUnit.{1} C)), E.IsTriequivalence :=
  RefinedNotions.SegalForm.exists_monoidalBicategory hD

variable {O : Type uO} {D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u}} {B : Type u'}
  [Bicategory.{w', v'} B] {C : MonoidalBicategory B} {B' : Type u₁} [Bicategory.{w₁, v₁} B']
  {C' : MonoidalBicategory B'} (K : MonoidalHomomorphismData C.tensorUnit C'.tensorUnit)

section Restriction

variable (E : Trifunctor D (indiscreteTricategory PUnit.{u₀ + 1} C)) (s : LabelledSimplex O)

/-- A monoidal homomorphism `K` from `C` gives values for the arrows of a trifunctor to `C`, which
are the values under `K` of those in `C`. -/
theorem restrictHom_obj {i j : Fin (s.len + 1)} (ij : i ≤ j) (τ : D.obj (op s)) :
    (restrictHom K E s ij).obj τ = K.obj ((E.hom s ij).obj τ) :=
  rfl

/-- The comparison of composites is that of `K`, followed by the value of that of the trifunctor. -/
theorem restrictComp_app {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k) (τ : D.obj (op s)) :
    (restrictComp K E s ij jk).hom.app τ =
      K.χ.hom.app ((E.hom s ij).obj τ, (E.hom s jk).obj τ) ≫ K.map ((E.χ s ij jk).hom.app τ) :=
  rfl

/-- The comparison of identities is that of `K`, followed by the value of that of the trifunctor. -/
theorem restrictId_app (i : Fin (s.len + 1)) (τ : D.obj (op s)) :
    (restrictId K E s i).hom.app τ = K.ι.hom ≫ K.map ((E.ι s i).hom.app τ) :=
  rfl

variable {E} (hE : E.IsTriequivalence)
include hE

/-- **(HTA1) is the axiom of a monoidal homomorphism** `K : C ⟶ C'` of monoidal bicategories, each
with its own pentagonator: for every Segal form of `C`, the values and cells of `K` on it satisfy
(HTA1) if and only if `K` does. -/
theorem hta1_homomorphism_iff :
    HTA1 E.segal (fun s _ _ => restrictHom K E s) (fun s _ _ _ => restrictComp K E s)
        (fun s _ _ _ _ => restrictAssoc K E s) ↔
      TensorComparison.HTA1 K.χ.hom K.ω C.pentagonator C'.pentagonator :=
  RefinedNotions.SegalForm.hta1_iff K E hE

/-- **(HTA2) is the axiom of a monoidal homomorphism** `K : C ⟶ C'` of monoidal bicategories, each
with its own middle unit cells: for every Segal form of `C`, the values and cells of `K` on it
satisfy (HTA2) if and only if `K` does. -/
theorem hta2_homomorphism_iff :
    HTA2 E.segal (fun s _ _ => restrictHom K E s) (fun s _ _ _ => restrictComp K E s)
        (restrictId K E) (fun s _ _ _ _ => restrictAssoc K E s) (fun s _ _ => restrictLeft K E s)
        (fun s _ _ => restrictRight K E s) ↔
      TensorComparison.HTA2 K.χ.hom K.ι.hom K.ω K.γ K.δ C.twoUnitors C'.twoUnitors :=
  RefinedNotions.SegalForm.hta2_iff K E hE

omit hE in
variable (E) in
/-- **A monoidal homomorphism is a trifunctor on every Segal form of its source.** -/
theorem exists_trifunctor_homomorphism (H : MonoidalHomomorphism C C') :
    ∃ T : Trifunctor D (indiscreteTricategory PUnit.{u₀ + 1} C'), ∀ (s : LabelledSimplex O)
      {i j : Fin (s.len + 1)} (ij : i ≤ j) (τ : D.obj (op s)),
        (T.hom s ij).obj τ = H.obj ((E.hom s ij).obj τ) :=
  ⟨restrictTrifunctor (K := { H with }) E H.hta1 H.hta2, fun _ _ _ _ _ => rfl⟩

end Restriction

section Words

variable (C) in
/-- **Every monoidal bicategory `C` has a trifunctor to it with all objects as values**: its source
is the monoid of the words of objects of `C`, its values are their tensor products. -/
theorem exists_word (A : B) :
    ∃ (b : (diagram (monoidNerve (FreeMonoid B))).obj (op ⟨1, fun _ => ⟨⟩⟩))
      (x : A ⟶ ((freeTrifunctor C (ι := PUnit.{u₀ + 1}) ⟨⟩).hom ⟨1, fun _ => ⟨⟩⟩ (i := 0) (j := 1)
        (Fin.zero_le 1)).obj b), Bicategory.IsEquivalence x :=
  isEssSurjAt_freeTrifunctor A

/-- **(HTA1) is the axiom of a monoidal homomorphism from any monoidal bicategory** `C`, with its
own pentagonator: it holds for the values and cells of `K` at the words in `C` if and only if `K`
satisfies it. -/
theorem hta1_words_iff : let E := freeTrifunctor C (ι := PUnit.{u₀ + 1}) ⟨⟩
    HTA1 E.segal (fun s _ _ => restrictHom K E s) (fun s _ _ _ => restrictComp K E s)
        (fun s _ _ _ _ => restrictAssoc K E s) ↔
      TensorComparison.HTA1 K.χ.hom K.ω C.pentagonator C'.pentagonator :=
  isEssSurjAt_freeTrifunctor.hta1_iff K

/-- **(HTA2) is the axiom of a monoidal homomorphism from any monoidal bicategory** `C`, with its
own middle unit cells: it holds for the values and cells of `K` at the words in `C` if and only if
`K` satisfies it. -/
theorem hta2_words_iff : let E := freeTrifunctor C (ι := PUnit.{u₀ + 1}) ⟨⟩
    HTA2 E.segal (fun s _ _ => restrictHom K E s) (fun s _ _ _ => restrictComp K E s)
        (restrictId K E) (fun s _ _ _ _ => restrictAssoc K E s) (fun s _ _ => restrictLeft K E s)
        (fun s _ _ => restrictRight K E s) ↔
      TensorComparison.HTA2 K.χ.hom K.ι.hom K.ω K.γ K.δ C.twoUnitors C'.twoUnitors :=
  isEssSurjAt_freeTrifunctor.hta2_iff K

variable (p m p' m' k w g d : ZMod 4)

/-- The pentagonator of the source counts: from `B³ℤ/4` with the pentagonator `p` to the one with
`p'`, the multiplication by `k` with the cells `ω = w` satisfies (HTA1) precisely if
`w = k p - p'`. -/
theorem hta1_deloopFour_iff :
    let K : MonoidalHomomorphismData (DeloopFour.monoidal p m).tensorUnit
      (DeloopFour.monoidal p' m').tensorUnit := DeloopFour.homData k w g d
    let E := freeTrifunctor (DeloopFour.monoidal p m) (ι := PUnit.{u₀ + 1}) ⟨⟩
    HTA1 E.segal (fun s _ _ => restrictHom K E s) (fun s _ _ _ => restrictComp K E s)
      (fun s _ _ _ _ => restrictAssoc K E s) ↔ w = k * p - p' :=
  (isEssSurjAt_freeTrifunctor.hta1_iff _).trans (DeloopFour.hta1_iff p m p' m' k w g d)

/-- The middle unit cells of the source count: those from `m` to `m'` satisfy (HTA2) precisely if
`g + d = w - k m + m'`. -/
theorem hta2_deloopFour_iff :
    let K : MonoidalHomomorphismData (DeloopFour.monoidal p m).tensorUnit
      (DeloopFour.monoidal p' m').tensorUnit := DeloopFour.homData k w g d
    let E := freeTrifunctor (DeloopFour.monoidal p m) (ι := PUnit.{u₀ + 1}) ⟨⟩
    HTA2 E.segal (fun s _ _ => restrictHom K E s) (fun s _ _ _ => restrictComp K E s)
      (restrictId K E) (fun s _ _ _ _ => restrictAssoc K E s) (fun s _ _ => restrictLeft K E s)
      (fun s _ _ => restrictRight K E s) ↔ g + d = w - k * m + m' :=
  (isEssSurjAt_freeTrifunctor.hta2_iff _).trans (DeloopFour.hta2_iff p m p' m' k w g d)

end Words

end SegalForm

end

end StatementNotions.TrifunctorTests
