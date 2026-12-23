import Canon.Topology.Category.DeltaGenerated.Quillen.Colimits
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition

universe u v w

open CategoryTheory Limits Topology MorphismProperty unitInterval

namespace DeltaGeneratedQuillen

/-- A closed T1 inclusion: a closed embedding every point outside whose image is closed. -/
def IsClosedT1Inclusion {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  IsClosedEmbedding f ∧ ∀ y, y ∉ Set.range f → IsClosed ({y} : Set Y)

/-- The closed T1 inclusions of `DeltaGenerated`, as a class of morphisms. -/
def closedT1Inclusions : MorphismProperty DeltaGenerated.{u} :=
  fun _ _ f => IsClosedT1Inclusion f.hom.hom

/-- A closed embedding into a T1 space is a closed T1 inclusion. -/
theorem isClosedT1Inclusion_of_t1 {X : Type v} {Y : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] [T1Space Y] {f : X → Y} (hf : IsClosedEmbedding f) :
    IsClosedT1Inclusion f :=
  ⟨hf, fun _ _ => isClosed_singleton⟩

/-- `dMap φ` is `φ` read through the homeomorphisms `dHomeo`. -/
theorem dMap_apply {K L : Type} [TopologicalSpace K] [DeltaGeneratedSpace K] [TopologicalSpace L]
    [DeltaGeneratedSpace L] (φ : C(K, L)) (x : (d.{u} K : Type u)) :
    (dMap.{u} φ).hom.hom x = (dHomeo.{u} L).symm (φ (dHomeo.{u} K x)) :=
  rfl

/-- The generators `∂Iⁿ → Iⁿ` are closed T1 inclusions. -/
theorem isClosedT1Inclusion_bdryIncl (n : ℕ) : closedT1Inclusions.{u} (bdryIncl.{u} n) := by
  refine isClosedT1Inclusion_of_t1 ?_
  have h : IsClosedEmbedding (⇑(dHomeo.{u} (I^(Fin n))).symm ∘ Subtype.val ∘
      ⇑(dHomeo.{u} (Cube.boundary (Fin n)))) :=
    (dHomeo.{u} _).symm.isClosedEmbedding.comp
      ((isClosed_boundary n).isClosedEmbedding_subtypeVal.comp (dHomeo.{u} _).isClosedEmbedding)
  exact h

/-- The generators lie in the closed T1 inclusions. -/
theorem Igen_le_closedT1Inclusions : Igen.{u} ≤ closedT1Inclusions.{u} := by
  rintro _ _ _ ⟨n⟩
  exact isClosedT1Inclusion_bdryIncl n

/-- P2 on a square: a pushout square of `DeltaGenerated` is a pushout square of `TopCat`. -/
theorem isPushout_toTop {A A' B B' : DeltaGenerated.{u}} {f : A ⟶ A'} {g : A ⟶ B}
    {f' : B ⟶ B'} {g' : A' ⟶ B'} (sq : IsPushout g f f' g') :
    IsPushout (DeltaGenerated.deltaGeneratedToTop.map g) (DeltaGenerated.deltaGeneratedToTop.map f)
      (DeltaGenerated.deltaGeneratedToTop.map f') (DeltaGenerated.deltaGeneratedToTop.map g') :=
  IsPushout.of_isColimit
    ((isColimitMapCoconePushoutCoconeEquiv _ sq.w).1 (isColimitMapCocone sq.isColimit))

/-- In a pushout square of `TopCat`, a set is closed when its two preimages are. -/
theorem isClosed_of_isPushout {A A' B B' : TopCat.{u}} {f : A ⟶ A'} {g : A ⟶ B}
    {f' : B ⟶ B'} {g' : A' ⟶ B'} (sq : IsPushout g f f' g') (S : Set B')
    (h1 : IsClosed (f' ⁻¹' S)) (h2 : IsClosed (g' ⁻¹' S)) : IsClosed S := by
  refine (TopCat.isClosed_iff_of_isColimit _ sq.isColimit S).2 ?_
  rintro (_ | (_ | _))
  · exact h1.preimage g.hom.continuous
  · exact h1
  · exact h2

/-- In a pushout square of types, the leg `inl` is injective at a point `a` outside the image of
the first map: `inl y = inl a` forces `y = a` (detected by a map to `ULift Prop`). -/
theorem types_inl_eq_of_not_mem {S X₁ X₂ : Type u} {f : S ⟶ X₁} {g : S ⟶ X₂}
    {c : PushoutCocone f g} (hc : IsColimit c) (a : X₁) (ha : a ∉ Set.range f) (y : X₁)
    (h : c.inl y = c.inl a) : y = a := by
  have w : f ≫ (↾fun x => ULift.up.{u} (x = a)) = g ≫ (↾fun _ => ULift.up.{u} False) := by
    ext s
    exact ⟨fun hs => ha ⟨s, hs⟩, False.elim⟩
  have hd := PushoutCocone.IsColimit.inl_desc hc _ _ w
  have h1 := ConcreteCategory.congr_hom hd y
  have h2 := ConcreteCategory.congr_hom hd a
  have h3 : ULift.up.{u} (y = a) = ULift.up.{u} (a = a) :=
    h1.symm.trans ((congrArg (PushoutCocone.IsColimit.desc hc _ _ w) h).trans h2)
  exact (congrArg ULift.down h3).mpr rfl

/-- A pushout in `TopCat` of a closed T1 inclusion is a closed T1 inclusion. -/
theorem isClosedT1Inclusion_of_isPushout {A A' B B' : TopCat.{u}} {f : A ⟶ A'} {g : A ⟶ B}
    {f' : B ⟶ B'} {g' : A' ⟶ B'} (sq : IsPushout g f f' g') (hf : IsClosedT1Inclusion f.hom) :
    IsClosedT1Inclusion f'.hom := by
  have sqT := (forget TopCat.{u}).map_isPushout sq
  have sqF := (forget TopCat.{u}).map_isPushout sq.flip
  have hinj : Function.Injective f := hf.1.injective
  have hmeet : ∀ x y, g' x = f' y ↔ ∃ s, f s = x ∧ g s = y := fun x y =>
    Types.pushoutCocone_inl_eq_inr_iff_of_isColimit sqF.isColimit hinj x y
  have hf'inj : Function.Injective f' :=
    Types.pushoutCocone_inr_injective_of_isColimit sqF.isColimit hinj
  refine ⟨IsClosedEmbedding.of_continuous_injective_isClosedMap f'.hom.continuous hf'inj ?_, ?_⟩
  · intro C hC
    refine isClosed_of_isPushout sq _ ?_ ?_
    · rw [Set.preimage_image_eq _ hf'inj]
      exact hC
    · have : g' ⁻¹' (f' '' C) = f '' (g ⁻¹' C) := by
        ext x
        constructor
        · rintro ⟨y, hy, hxy⟩
          obtain ⟨s, hs, hgs⟩ := (hmeet x y).1 hxy.symm
          exact ⟨s, by rw [Set.mem_preimage, hgs]; exact hy, hs⟩
        · rintro ⟨s, hs, rfl⟩
          exact ⟨g s, hs, ((hmeet (f s) (g s)).2 ⟨s, rfl, rfl⟩).symm⟩
      rw [this]
      exact hf.1.isClosedMap _ (hC.preimage g.hom.continuous)
  · intro p hp
    rcases Types.eq_or_eq_of_isPushout' sqT p with ⟨b, hb⟩ | ⟨a, hpa, ha⟩
    · exact absurd ⟨b, hb⟩ hp
    · have hpa' : g' a = p := hpa
      have ha' : a ∉ Set.range f := ha
      refine isClosed_of_isPushout sq _ ?_ ?_
      · have : f' ⁻¹' {p} = ∅ := by
          ext y
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          intro hy
          obtain ⟨s, hs, -⟩ := (hmeet a y).1 (hpa'.trans hy.symm)
          exact ha' ⟨s, hs⟩
        rw [this]
        exact isClosed_empty
      · have : g' ⁻¹' {p} = {a} := by
          ext y
          simp only [Set.mem_preimage, Set.mem_singleton_iff]
          refine ⟨fun hy => types_inl_eq_of_not_mem sqF.isColimit a ha' y (hy.trans hpa'.symm),
            fun hy => hy ▸ hpa'⟩
        rw [this]
        exact hf.2 a ha'

/-- The closed T1 inclusions of `DeltaGenerated` are stable under cobase change (the pushout is
computed in `TopCat`, by P2). -/
instance closedT1Inclusions_isStableUnderCobaseChange :
    closedT1Inclusions.{u}.IsStableUnderCobaseChange where
  of_isPushout sq hf := isClosedT1Inclusion_of_isPushout (isPushout_toTop sq) hf

/-- In a coproduct of types, `ι j x = ι k y` forces `j = k` and `x ≍ y` (detected by a map to
`ULift Prop`). -/
theorem types_coprod_eq {J : Type w} {F : Discrete J ⥤ Type u} {c : Cocone F} (hc : IsColimit c)
    {j k : Discrete J} (x : F.obj j) (y : F.obj k) (h : c.ι.app j x = c.ι.app k y) :
    j = k ∧ x ≍ y := by
  let s : Cocone F :=
    ⟨ULift.{u} Prop, Discrete.natTrans fun i => ↾fun z => ULift.up (i = k ∧ z ≍ y)⟩
  have h1 := ConcreteCategory.congr_hom (hc.fac s j) x
  have h2 := ConcreteCategory.congr_hom (hc.fac s k) y
  have h3 : ULift.up.{u} (j = k ∧ x ≍ y) = ULift.up.{u} (k = k ∧ y ≍ y) :=
    h1.symm.trans ((congrArg (hc.desc s) h).trans h2)
  exact (congrArg ULift.down h3).mpr ⟨rfl, HEq.rfl⟩

/-- The closed T1 inclusions of `DeltaGenerated` are stable under coproducts of any shape (the
coproduct is computed in `TopCat`, by P2, and there it is the disjoint sum). -/
instance closedT1Inclusions_isStableUnderCoproductsOfShape (J : Type w) :
    closedT1Inclusions.{u}.IsStableUnderCoproductsOfShape J where
  condition X₁ X₂ c₁ c₂ h₁ h₂ f hf φ hφ := by
    have t₁ := isColimitMapCocone h₁
    have t₂ := isColimitMapCocone h₂
    obtain ⟨s₁⟩ := PreservesColimit.preserves (F := forget TopCat.{u}) t₁
    obtain ⟨s₂⟩ := PreservesColimit.preserves (F := forget TopCat.{u}) t₂
    have hφx : ∀ j x, φ.hom.hom ((c₁.ι.app j).hom.hom x) =
        (c₂.ι.app j).hom.hom ((f.app j).hom.hom x) := fun j x =>
      congrArg (fun m => m.hom.hom x) (hφ j)
    have hfj : ∀ j, IsClosedT1Inclusion (f.app j).hom.hom := hf
    have surj₁ : ∀ p : (c₁.pt : Type u), ∃ j x, (c₁.ι.app j).hom.hom x = p :=
      fun p => Types.jointly_surjective_of_isColimit s₁ p
    have surj₂ : ∀ p : (c₂.pt : Type u), ∃ j y, (c₂.ι.app j).hom.hom y = p :=
      fun p => Types.jointly_surjective_of_isColimit s₂ p
    have disj : ∀ {j k : Discrete J} (x : (X₂.obj j : Type u)) (y : (X₂.obj k : Type u)),
        (c₂.ι.app j).hom.hom x = (c₂.ι.app k).hom.hom y → j = k ∧ x ≍ y :=
      fun x y h => types_coprod_eq s₂ x y h
    have crit : ∀ S : Set (c₂.pt : Type u),
        (∀ j, IsClosed ((c₂.ι.app j).hom.hom ⁻¹' S)) → IsClosed S :=
      fun S hS => (TopCat.isClosed_iff_of_isColimit _ t₂ S).2 hS
    have inj : Function.Injective φ.hom.hom := by
      intro p q hpq
      obtain ⟨j, x, rfl⟩ := surj₁ p
      obtain ⟨k, y, rfl⟩ := surj₁ q
      rw [hφx, hφx] at hpq
      obtain ⟨rfl, hxy⟩ := disj _ _ hpq
      rw [(hfj j).1.injective (eq_of_heq hxy)]
    refine ⟨IsClosedEmbedding.of_continuous_injective_isClosedMap φ.hom.hom.continuous inj ?_, ?_⟩
    · intro C hC
      refine crit _ fun k => ?_
      have : (c₂.ι.app k).hom.hom ⁻¹' (φ.hom.hom '' C) =
          (f.app k).hom.hom '' ((c₁.ι.app k).hom.hom ⁻¹' C) := by
        ext y
        constructor
        · rintro ⟨p, hp, hpy⟩
          obtain ⟨j, x, rfl⟩ := surj₁ p
          rw [hφx] at hpy
          obtain ⟨rfl, hxy⟩ := disj _ _ hpy
          exact ⟨x, hp, eq_of_heq hxy⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨_, hx, hφx k x⟩
      rw [this]
      exact (hfj k).1.isClosedMap _ (hC.preimage (c₁.ι.app k).hom.hom.continuous)
    · intro p hp
      obtain ⟨k, y, rfl⟩ := surj₂ p
      have hy : y ∉ Set.range (f.app k).hom.hom := by
        rintro ⟨x, rfl⟩
        exact hp ⟨_, hφx k x⟩
      refine crit _ fun j => ?_
      by_cases hjk : j = k
      · subst hjk
        have : (c₂.ι.app j).hom.hom ⁻¹' {(c₂.ι.app j).hom.hom y} = {y} := by
          ext z
          simp only [Set.mem_preimage, Set.mem_singleton_iff]
          exact ⟨fun hz => eq_of_heq (disj _ _ hz).2, fun hz => hz ▸ rfl⟩
        rw [this]
        exact (hfj j).2 y hy
      · have : (c₂.ι.app j).hom.hom ⁻¹' {(c₂.ι.app k).hom.hom y} = ∅ := by
          ext z
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          exact fun hz => hjk (disj _ _ hz).1
        rw [this]
        exact isClosed_empty

/-- The closed T1 inclusions of `DeltaGenerated` are stable under coproducts. -/
instance closedT1Inclusions_isStableUnderCoproducts :
    closedT1Inclusions.{u}.IsStableUnderCoproducts.{w} where

/-- A composite of closed T1 inclusions is a closed T1 inclusion. -/
theorem IsClosedT1Inclusion.comp {X : Type u} {Y : Type v} {Z : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {f : X → Y} {g : Y → Z}
    (hg : IsClosedT1Inclusion g) (hf : IsClosedT1Inclusion f) : IsClosedT1Inclusion (g ∘ f) := by
  refine ⟨hg.1.comp hf.1, fun z hz => ?_⟩
  by_cases h : z ∈ Set.range g
  · obtain ⟨y, rfl⟩ := h
    have hy : y ∉ Set.range f := fun ⟨x, hx⟩ => hz ⟨x, by rw [Function.comp_apply, hx]⟩
    have := hg.1.isClosedMap _ (hf.2 y hy)
    rwa [Set.image_singleton] at this
  · exact hg.2 z h

/-- A composite of closed T1 inclusions of `DeltaGenerated` is a closed T1 inclusion. -/
theorem closedT1Inclusions_comp {X Y Z : DeltaGenerated.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : closedT1Inclusions f) (hg : closedT1Inclusions g) : closedT1Inclusions (f ≫ g) :=
  IsClosedT1Inclusion.comp (f := f.hom.hom) (g := g.hom.hom) hg hf

/-- A homeomorphism is a closed T1 inclusion. -/
theorem isClosedT1Inclusion_homeomorph {X : Type v} {Y : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : IsClosedT1Inclusion e :=
  ⟨e.isClosedEmbedding, fun y hy => absurd ⟨e.symm y, e.apply_symm_apply y⟩ hy⟩

/-- The identity is a closed T1 inclusion. -/
theorem isClosedT1Inclusion_id {X : Type v} [TopologicalSpace X] :
    IsClosedT1Inclusion (id : X → X) :=
  isClosedT1Inclusion_homeomorph (Homeomorph.refl X)

/-- A chain in `TopCat` (indexed by a nonempty linear order) all of whose transitions are closed
T1 inclusions: every inclusion into its colimit is a closed T1 inclusion (Hovey 2.4.2). -/
theorem isClosedT1Inclusion_ι_of_chain {K : Type w} [LinearOrder K] [Nonempty K]
    {G : K ⥤ TopCat.{u}} {c : Cocone G} (hc : IsColimit c)
    (hG : ∀ (i k : K) (h : i ≤ k), IsClosedT1Inclusion (G.map (homOfLE h)).hom) (i : K) :
    IsClosedT1Inclusion (c.ι.app i).hom := by
  obtain ⟨s⟩ := PreservesColimit.preserves (F := forget TopCat.{u}) hc
  have compat : ∀ (i k : K) (h : i ≤ k) (x : G.obj i),
      (c.ι.app k).hom ((G.map (homOfLE h)).hom x) = (c.ι.app i).hom x :=
    fun i k h x => ConcreteCategory.congr_hom (c.w (homOfLE h)) x
  have surj : ∀ p : (c.pt : Type u), ∃ k y, (c.ι.app k).hom y = p :=
    fun p => Types.jointly_surjective_of_isColimit s p
  have eqv : ∀ (i j : K) (x : G.obj i) (y : G.obj j), (c.ι.app i).hom x = (c.ι.app j).hom y →
      ∃ k, ∃ (hi : i ≤ k) (hj : j ≤ k),
        (G.map (homOfLE hi)).hom x = (G.map (homOfLE hj)).hom y := by
    intro i j x y h
    obtain ⟨k, f, g, hfg⟩ := (Types.FilteredColimit.isColimit_eq_iff _ s).1 h
    exact ⟨k, leOfHom f, leOfHom g, hfg⟩
  have inj : ∀ i, Function.Injective (c.ι.app i).hom := by
    intro i x y h
    obtain ⟨k, hi, hi', hxy⟩ := eqv i i x y h
    exact (hG i k hi).1.injective hxy
  have crit : ∀ S : Set (c.pt : Type u), (∀ k, IsClosed ((c.ι.app k).hom ⁻¹' S)) → IsClosed S :=
    fun S hS => (TopCat.isClosed_iff_of_isColimit _ hc S).2 hS
  have img : ∀ (i : K) (C : Set (G.obj i)), IsClosed C → IsClosed ((c.ι.app i).hom '' C) := by
    intro i C hC
    refine crit _ fun k => ?_
    rcases le_total k i with hki | hik
    · have : (c.ι.app k).hom ⁻¹' ((c.ι.app i).hom '' C) = (G.map (homOfLE hki)).hom ⁻¹' C := by
        ext y
        constructor
        · rintro ⟨x, hx, hxy⟩
          rw [← compat k i hki y] at hxy
          rw [Set.mem_preimage, ← inj i hxy]
          exact hx
        · intro hy
          exact ⟨_, hy, compat k i hki y⟩
      rw [this]
      exact hC.preimage (G.map _).hom.continuous
    · have : (c.ι.app k).hom ⁻¹' ((c.ι.app i).hom '' C) = (G.map (homOfLE hik)).hom '' C := by
        ext y
        constructor
        · rintro ⟨x, hx, hxy⟩
          rw [← compat i k hik x] at hxy
          exact ⟨x, hx, inj k hxy⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x, hx, (compat i k hik x).symm⟩
      rw [this]
      exact (hG i k hik).1.isClosedMap _ hC
  refine ⟨IsClosedEmbedding.of_continuous_injective_isClosedMap (c.ι.app i).hom.continuous
    (inj i) fun C hC => img i C hC, fun p hp => ?_⟩
  obtain ⟨k, y, rfl⟩ := surj p
  rcases le_total k i with hki | hik
  · exact absurd ⟨_, compat k i hki y⟩ hp
  · have hy : y ∉ Set.range (G.map (homOfLE hik)).hom := by
      rintro ⟨x, rfl⟩
      exact hp ⟨x, (compat i k hik x).symm⟩
    have := img k _ ((hG i k hik).2 y hy)
    rwa [Set.image_singleton] at this

/-- In a well-order-continuous chain of `DeltaGenerated` whose successor steps are closed T1
inclusions, every transition `F i ⟶ F j` is a closed T1 inclusion (transfinite induction on `j`;
at a limit `j`, `F j` is the colimit of the earlier stages, computed in `TopCat` by P2). -/
theorem transitions_of_succ {J : Type w} [LinearOrder J] [SuccOrder J] [OrderBot J]
    [WellFoundedLT J] {F : J ⥤ DeltaGenerated.{u}} [F.IsWellOrderContinuous]
    (hF : ∀ j, ¬IsMax j → closedT1Inclusions (F.map (homOfLE (Order.le_succ j))))
    (j i : J) (hij : i ≤ j) : closedT1Inclusions (F.map (homOfLE hij)) := by
  induction j using WellFoundedLT.induction generalizing i with
  | _ j ih =>
  rcases eq_or_lt_of_le hij with rfl | hlt
  · have : F.map (homOfLE hij) = 𝟙 _ := F.map_id _
    rw [this]
    exact isClosedT1Inclusion_id
  · by_cases hj : Order.IsSuccPrelimit j
    · obtain ⟨hc⟩ := Functor.IsWellOrderContinuous.nonempty_isColimit (F := F) j
        ⟨not_isMin_of_lt hlt, hj⟩
      have : Nonempty (Set.Iio j) := ⟨⟨i, hlt⟩⟩
      exact isClosedT1Inclusion_ι_of_chain (isColimitMapCocone hc)
        (fun a b hab => ih b.1 b.2 a.1 hab) ⟨i, hlt⟩
    · obtain ⟨a, ha⟩ := Order.not_isSuccPrelimit_iff.1 hj
      have hia : i ≤ a := ha.le_of_lt hlt
      have hamax : ¬IsMax a := not_isMax_of_lt ha.lt
      have hcomp : F.map (homOfLE hij) =
          F.map (homOfLE hia) ≫ F.map (homOfLE (ha.succ_eq ▸ Order.le_succ a)) := by
        rw [← F.map_comp]
        rfl
      rw [hcomp]
      have hs : closedT1Inclusions (F.map (homOfLE (ha.succ_eq ▸ Order.le_succ a))) := by
        have h1 := hF a hamax
        revert h1
        generalize_proofs p q
        revert p q
        rw [ha.succ_eq]
        intro p q h1
        exact h1
      exact closedT1Inclusions_comp (ih a ha.lt i hia) hs

/-- The closed T1 inclusions of `DeltaGenerated` are stable under transfinite compositions of
every shape. -/
instance closedT1Inclusions_isStableUnderTransfiniteCompositionOfShape (J : Type w)
    [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J] :
    closedT1Inclusions.{u}.IsStableUnderTransfiniteCompositionOfShape J where
  le := by
    rintro X Y f ⟨h⟩
    have := h.isWellOrderContinuous
    have htr := transitions_of_succ (F := h.F) h.map_mem
    have hι := isClosedT1Inclusion_ι_of_chain (isColimitMapCocone h.isColimit)
      (fun a b hab => htr b a hab) ⊥
    have hι' : closedT1Inclusions (h.incl.app ⊥) := hι
    have hiso : closedT1Inclusions h.isoBot.inv := isClosedT1Inclusion_homeomorph
      (TopCat.homeoOfIso (DeltaGenerated.deltaGeneratedToTop.mapIso h.isoBot.symm))
    rw [← h.fac]
    exact closedT1Inclusions_comp hiso hι'

/-- The closed T1 inclusions of `DeltaGenerated` are stable under transfinite compositions. -/
instance closedT1Inclusions_isStableUnderTransfiniteComposition :
    closedT1Inclusions.{u}.IsStableUnderTransfiniteComposition.{w} where

/-- C1a (Hovey 2.4.2): relative `I`-cell complexes (transfinite composites of pushouts of
coproducts of generators `∂Iⁿ → Iⁿ`) are closed T1 inclusions. -/
def C1_cellMaps : Prop :=
  transfiniteCompositions.{u} (coproducts.{u} Igen.{u}).pushouts ≤ closedT1Inclusions.{u}

/-- C1a holds. -/
theorem c1_cellMaps : C1_cellMaps.{u} := by
  rw [C1_cellMaps, transfiniteCompositions_le_iff, pushouts_le_iff, coproducts_le_iff]
  exact Igen_le_closedT1Inclusions

end DeltaGeneratedQuillen
