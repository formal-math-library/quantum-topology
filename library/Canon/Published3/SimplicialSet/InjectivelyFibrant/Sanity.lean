/-
Tests for injectively fibrant diagrams of simplicial sets.
-/
import Canon.Lemmas.SSet.CodiscreteMaps
import Canon.Lemmas.SSet.KanLifting
import Canon.Lemmas.SimplicialPresheaf.Cotensor
import Canon.Lemmas.SimplicialPresheaf.MappingSpaceInvariance
import Canon.Published3.SimplicialSet.InjectivelyFibrant
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Tests for injectively fibrant diagrams

* They are the diagrams whose map to the point is an injective fibration.
* Their values are Kan complexes, and a diagram on one point is injectively fibrant exactly when its
  value is a Kan complex. Constant diagrams of Kan complexes on a category with a terminal object
  are examples.
* The inclusion of a point in a contractible Kan complex with two vertices, a diagram with two
  objects, is not injectively fibrant although its values are Kan complexes.
-/

namespace Published3.InjectivelyFibrantSanity

open CategoryTheory Limits Simplicial

universe u v w

section

variable {J : Type u} [Category.{v} J] {Z : J ⥤ SSet.{w}}

/-- Link. The injectively fibrant diagrams are those with an injective fibration to the point. -/
theorem isInjectivelyFibrant_iff_injectiveFibrations :
    IsInjectivelyFibrant Z ↔ SimplicialPresheaf.injectiveFibrations J (terminal.from Z) := by
  constructor
  · intro h A B i hi
    have : Mono i := (NatTrans.mono_iff_mono_app i).2 hi.1
    refine ⟨fun {f g} _ => ?_⟩
    obtain ⟨l, hl⟩ := h i
      (fun j => (SimplicialPresheaf.weakEquivalences_iff_isWeakEquivalence _).1 (hi.2 j)) f
    exact ⟨⟨⟨l, hl, terminal.hom_ext _ _⟩⟩⟩
  · intro h A B i _ hi f
    have hl := h i ⟨(NatTrans.mono_iff_mono_app i).1 inferInstance,
      fun j => (SimplicialPresheaf.weakEquivalences_iff_isWeakEquivalence _).2 (hi j)⟩
    have sq : CommSq f i (terminal.from Z) (terminal.from B) := ⟨terminal.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_left⟩

/-- Example. The constant diagram of a Kan complex on a category with a terminal object. -/
theorem isInjectivelyFibrant_const {t : J} (ht : IsTerminal t) (K : SSet.{w}) [SSet.KanComplex K] :
    IsInjectivelyFibrant ((Functor.const J).obj K) :=
  isInjectivelyFibrant_iff_injectiveFibrations.2
    (SSet.KanHomotopy.injectiveFibrations_const_of_kanComplex ht K)

end

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- Property. The values of an injectively fibrant diagram on a small category are Kan complexes. -/
theorem kanComplex_obj {I : Type u} [SmallCategory I] {Z : I ⥤ SSet.{u}}
    (hZ : IsInjectivelyFibrant Z) (j : I) : SSet.KanComplex (Z.obj j) := by
  refine (isFibrant_iff _).2 ⟨?_⟩
  rw [SSet.modelCategoryQuillen.fibrations_eq]
  intro A B i hi
  have han : SSet.anodyneExtensions i := MorphismProperty.le_llp_rlp _ _ hi
  have hmono : Mono i := by
    simp only [J, MorphismProperty.iSup_iff] at hi
    obtain ⟨n, ⟨k⟩⟩ := hi
    infer_instance
  have happ (W : MorphismProperty SSet.{u}) [W.IsStableUnderCoproducts] (hW : W i) (t : I) :
      W (((evaluationLeftAdjoint SSet.{u} j).map i).app t) := by
    have h : ((evaluationLeftAdjoint SSet.{u} j).map i).app t =
        Limits.Sigma.map fun _ : j ⟶ t => i :=
      Limits.Sigma.hom_ext _ _ fun k =>
        (Limits.Sigma.ι_desc _ _).trans (Limits.Sigma.ι_map (fun _ : j ⟶ t => i) k).symm
    exact h ▸ MorphismProperty.colimMap _ fun _ => hW
  have : ∀ t, Mono (((evaluationLeftAdjoint SSet.{u} j).map i).app t) :=
    happ (MorphismProperty.monomorphisms _) hmono
  have := NatTrans.mono_of_mono_app ((evaluationLeftAdjoint SSet.{u} j).map i)
  refine ⟨fun {f _} _ => ?_⟩
  obtain ⟨g, hg⟩ := hZ ((evaluationLeftAdjoint SSet.{u} j).map i)
    (fun t => (SimplicialPresheaf.weakEquivalences_iff_isWeakEquivalence _).1
      (SSet.KanHomotopy.weakEquivalences_of_anodyneExtensions (happ _ han t)))
    (((evaluationAdjunctionRight SSet.{u} j).homEquiv _ _).symm f)
  refine ⟨⟨⟨(evaluationAdjunctionRight SSet.{u} j).homEquiv _ _ g, ?_, terminal.hom_ext _ _⟩⟩⟩
  rw [← Adjunction.homEquiv_naturality_left, hg, Equiv.apply_symm_apply]

/-- Value. The diagrams on one point are the Kan complexes. -/
theorem isInjectivelyFibrant_iff_kanComplex (K : SSet.{u}) :
    IsInjectivelyFibrant ((Functor.const (Discrete PUnit.{u + 1})).obj K) ↔ SSet.KanComplex K :=
  ⟨fun h => kanComplex_obj h ⟨⟨⟩⟩, fun _ =>
    isInjectivelyFibrant_const (t := ⟨⟨⟩⟩) (IsTerminal.ofUniqueHom (fun _ => 𝟙 _)
      fun _ _ => Subsingleton.elim _ _) K⟩

/-- Non-example. The inclusion of a point in a contractible Kan complex with two vertices. -/
theorem not_isInjectivelyFibrant_vertex : ¬ IsInjectivelyFibrant (ComposableArrows.mk₁
    (SSet.codisc.ofVertices Δ[0] fun _ => false : Δ[0] ⟶ SSet.codisc Bool)) := by
  intro h
  set vertex : Δ[0] ⟶ SSet.codisc Bool := SSet.codisc.ofVertices Δ[0] fun _ => false
  have hv : vertex ≫ SSet.stdSimplex.isTerminalObj₀.from _ = 𝟙 Δ[0] :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hmono : Mono vertex := (SplitMono.mk _ hv).mono
  let i : ComposableArrows.mk₁ vertex ⟶ ComposableArrows.mk₁ (𝟙 (SSet.codisc Bool)) :=
    ComposableArrows.homMk₁ vertex (𝟙 _)
  have hi : ∀ j, Mono (i.app j) := by
    intro j
    fin_cases j
    · exact hmono
    · exact inferInstanceAs (Mono (𝟙 (SSet.codisc Bool)))
  have := NatTrans.mono_of_mono_app i
  obtain ⟨r, hr⟩ := h i (fun j => by
    rw [← SimplicialPresheaf.weakEquivalences_iff_isWeakEquivalence]
    fin_cases j
    · exact SSet.KanHomotopy.weakEquivalences_of_section _ _ hv
        (SSet.MappingSpace.weakEquivalences_from_codisc Bool)
    · exact SSet.KanHomotopy.weakEquivalences_isIso (𝟙 _)) (𝟙 _)
  have h1 : r.app 1 = 𝟙 (SSet.codisc Bool) :=
    (Category.id_comp (r.app 1)).symm.trans (NatTrans.congr_app hr 1)
  have h0 : (r.app 0 : SSet.codisc Bool ⟶ Δ[0]) ≫ vertex = 𝟙 (SSet.codisc Bool) :=
    ((r.naturality (homOfLE (zero_le_one (α := Fin 2)))).symm.trans (Category.id_comp _)).trans h1
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app h0 (Opposite.op ⦋0⦌)) fun _ => true
  exact Bool.false_ne_true (congrFun h2 0)

end Published3.InjectivelyFibrantSanity
