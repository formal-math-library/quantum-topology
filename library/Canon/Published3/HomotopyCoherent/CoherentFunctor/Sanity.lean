/-
Tests for homotopy coherent diagrams in a simplicial category.
-/
import Canon.InfinityCat.CoherentNerve
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Published3.HomotopyCoherent.CoherentFunctor

/-!
# Tests for homotopy coherent diagrams
-/

namespace Published3.CoherentFunctor

universe v u v' u' v'' u''

open CategoryTheory MonoidalCategory SimplicialCategory Opposite Simplicial CoherentNerve

section General

variable {P : Type u'} [Category.{v'} P] {C : Type u} [Category.{v} C] [SimplicialCategory C]
  (F : CoherentFunctor P C)

/-- The map of a chain from one of its vertices to a later one, for the path that leaves out the
vertices between. -/
noncomputable def chainMap {n : ℕ} (σ : ComposableArrows P n) (i j : Fin (n + 1)) (h : i ≤ j) :
    F.obj (σ.obj i) ⟶ F.obj (σ.obj j) :=
  (homEquiv' _ _).symm ((F.map σ ⟨i⟩ ⟨j⟩).app (op ⦋0⦌)
    (homEquiv' _ _ (edgePath (J := ULift.{v} (Fin (n + 1))) ⟨i⟩ ⟨j⟩ h)))

/-- The map of an arrow. -/
noncomputable def arrow {p q : P} (f : p ⟶ q) : F.obj p ⟶ F.obj q :=
  F.chainMap (ComposableArrows.mk₁ f) 0 1 (Fin.zero_le _)

/-- The simplicial functor on the thickening of a chain. -/
def chainFunctor {n : ℕ} (σ : ComposableArrows P n) :
    EnrichedFunctor SSet (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C where
  obj i := F.obj (σ.obj i.as.down)
  map i j := F.map σ i.as j.as
  map_id i := F.map_id σ i.as
  map_comp i j k := F.map_comp σ i.as j.as k.as

theorem underlying_chainFunctor {n : ℕ} (σ : ComposableArrows P n) {i j : Fin (n + 1)}
    (h : i ≤ j) : (underlying (F.chainFunctor σ)).map
      (edgePath (J := ULift.{v} (Fin (n + 1))) ⟨i⟩ ⟨j⟩ h) = F.chainMap σ i j h :=
  underlying_map _ _

theorem chainMap_reindex {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1))
    (σ : ComposableArrows P n) {i j : Fin (m + 1)} (h : i ≤ j) :
    F.chainMap (θ.monotone.functor ⋙ σ) i j h = F.chainMap σ (θ i) (θ j) (θ.monotone h) := by
  let S := (SimplicialThickening.functor (OrderHom.uliftMap.{0, 0, v, v} θ)).comp SSet
    (F.chainFunctor σ)
  let e := edgePath (J := ULift.{v} (Fin (m + 1))) ⟨i⟩ ⟨j⟩ h
  have h1 : F.chainMap (θ.monotone.functor ⋙ σ) i j h = (underlying S).map e :=
    (congrArg (fun g => (homEquiv' _ _).symm (g.app _ (homEquiv' _ _ e)))
      (F.map_reindex θ σ ⟨i⟩ ⟨j⟩)).trans (underlying_map S e).symm
  refine h1.trans ((underlying_comp_map _ _ e).trans ?_)
  refine Eq.trans ?_ (F.underlying_chainFunctor σ (θ.monotone h))
  exact congrArg (underlying (F.chainFunctor σ)).map
    (underlying_functor_map_edgePath θ.uliftMap ⟨i⟩ ⟨j⟩ h)

theorem chainMap_congr {n : ℕ} {σ τ : ComposableArrows P n} (e : σ = τ) {i j : Fin (n + 1)}
    (h : i ≤ j) : F.chainMap σ i j h = eqToHom (by rw [e]) ≫ F.chainMap τ i j h ≫
      eqToHom (by rw [e]) := by
  subst e
  simp

/-- The map of a chain from one vertex to another is the map of the arrow between them. -/
theorem arrow_map {n : ℕ} (σ : ComposableArrows P n) {i j : Fin (n + 1)} (h : i ≤ j) :
    F.arrow (σ.map (homOfLE h)) = F.chainMap σ i j h := by
  let θ : Fin 2 →o Fin (n + 1) := ⟨![i, j], by
    rw [Fin.monotone_iff_le_succ]
    intro k
    fin_cases k
    exact h⟩
  have e : ComposableArrows.mk₁ (σ.map (homOfLE h)) = θ.monotone.functor ⋙ σ :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine (F.chainMap_congr e (i := 0) (j := 1) (Fin.zero_le _)).trans ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).trans (F.chainMap_reindex θ σ _)

/-- An identity goes to the identity. -/
theorem arrow_id (p : P) : F.arrow (𝟙 p) = 𝟙 (F.obj p) := by
  refine (F.arrow_map (ComposableArrows.mk₀ p) (le_refl 0)).trans ?_
  refine (F.underlying_chainFunctor (ComposableArrows.mk₀ p) (le_refl 0)).symm.trans ?_
  exact (congrArg (underlying (F.chainFunctor (ComposableArrows.mk₀ p))).map
    (edgePath_self (⟨0⟩ : ULift.{v} (Fin 1)) le_rfl)).trans
      ((underlying (F.chainFunctor (ComposableArrows.mk₀ p))).map_id _)

/-- There is a homotopy from the map of a composite arrow to the composite of the maps. -/
theorem exists_homotopy_arrow_comp {p q r : P} (f : p ⟶ q) (g : q ⟶ r) :
    ∃ e : (sHom (F.obj p) (F.obj r)) _⦋1⦌,
      (sHom (F.obj p) (F.obj r)).δ 1 e = homEquiv' _ _ (F.arrow (f ≫ g)) ∧
        (sHom (F.obj p) (F.obj r)).δ 0 e = homEquiv' _ _ (F.arrow f ≫ F.arrow g) := by
  let σ := ComposableArrows.mk₂ f g
  have h01 : (0 : Fin 3) ≤ 1 := by decide
  have h12 : (1 : Fin 3) ≤ 2 := by decide
  let a := edgePath (J := ULift.{v} (Fin 3)) ⟨0⟩ ⟨1⟩ h01
  let b := edgePath (J := ULift.{v} (Fin 3)) ⟨1⟩ ⟨2⟩ h12
  let c := edgePath (J := ULift.{v} (Fin 3)) ⟨0⟩ ⟨2⟩ (h01.trans h12)
  have hf : F.arrow f = (underlying (F.chainFunctor σ)).map a :=
    (F.arrow_map σ h01).trans (F.underlying_chainFunctor σ h01).symm
  have hg : F.arrow g = (underlying (F.chainFunctor σ)).map b :=
    (F.arrow_map σ h12).trans (F.underlying_chainFunctor σ h12).symm
  have hfg : F.arrow (f ≫ g) = (underlying (F.chainFunctor σ)).map c :=
    (F.arrow_map σ (h01.trans h12)).trans (F.underlying_chainFunctor σ (h01.trans h12)).symm
  obtain ⟨e, h1, h0⟩ := exists_edge_of_hom (F.chainFunctor σ) (p := c) (q := a ≫ b)
    ⟨⟨⟨by
      rintro t (rfl | rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)⟩⟩⟩
  refine ⟨e, ((homEquiv' _ _).symm_apply_eq.1 h1).trans (congrArg (homEquiv' _ _) hfg.symm),
    ((homEquiv' _ _).symm_apply_eq.1 h0).trans (congrArg (homEquiv' _ _) ?_)⟩
  exact ((underlying (F.chainFunctor σ)).map_comp a b).trans (congrArg₂ (· ≫ ·) hf hg).symm

/-- The maps of a restricted diagram. -/
theorem restrict_arrow {Q : Type u''} [Category.{v''} Q] (G : Q ⥤ P) {p q : Q} (f : p ⟶ q) :
    (F.restrict G).arrow f = F.arrow (G.map f) :=
  (F.arrow_map (ComposableArrows.mk₁ f ⋙ G) (Fin.zero_le (1 : Fin 2))).symm

end General

section Universal

variable (J : Type v) [LinearOrder J]

/-- A chain in a linear order as a monotone map. -/
def chainHom {J : Type v} [LinearOrder J] {n : ℕ} (σ : ComposableArrows J n) :
    ULift.{v} (Fin (n + 1)) →o J :=
  ⟨fun i => σ.obj i.down, fun _ _ h => leOfHom (σ.map (homOfLE h))⟩

theorem enrichedFunctor_map_congr {E : Type*} [Category.{v} E] [SimplicialCategory E] {C : Type*}
    [Category.{v} C] [SimplicialCategory C] {S T : EnrichedFunctor SSet.{v} E C} (h : S = T)
    (i j : E) : S.map i j = T.map i j ≫ eqToHom (by rw [h]) := by
  subst h
  simp

/-- The universal homotopy coherent diagram on a linear order, in its simplicial thickening. -/
def universal : CoherentFunctor J (SimplicialThickening J) where
  obj j := ⟨j⟩
  map σ i j := thickeningPaths.map (chainHom σ) i j
  map_id σ i := (SimplicialThickening.functor (chainHom σ)).map_id ⟨i⟩
  map_comp σ i j k := (SimplicialThickening.functor (chainHom σ)).map_comp ⟨i⟩ ⟨j⟩ ⟨k⟩
  map_reindex θ σ i j := (enrichedFunctor_map_congr
    (SimplicialThickening.functor_comp θ.uliftMap (chainHom σ)) ⟨i⟩ ⟨j⟩).trans (Category.comp_id _)

theorem universal_arrow {i j : J} (h : i ≤ j) :
    (universal J).arrow (homOfLE h) = edgePath i j h :=
  underlying_functor_map_edgePath (chainHom (ComposableArrows.mk₁ (homOfLE h))) _ _ _

/-- The universal diagram does not commute strictly. -/
theorem universal_arrow_comp_ne {i j k : J} (hij : i < j) (hjk : j < k) :
    (universal J).arrow (homOfLE hij.le ≫ homOfLE hjk.le) ≠
      (universal J).arrow (homOfLE hij.le) ≫ (universal J).arrow (homOfLE hjk.le) := by
  intro h
  have h1 : edgePath i k (hij.trans hjk).le = edgePath i j hij.le ≫ edgePath j k hjk.le :=
    (universal_arrow J _).symm.trans (h.trans (congrArg₂ (· ≫ ·) (universal_arrow J hij.le)
      (universal_arrow J hjk.le)))
  have h2 : j ∈ (edgePath i k (hij.trans hjk).le).I := by
    rw [h1]
    exact Or.inl (Or.inr rfl)
  rcases h2 with h2 | h2
  · exact hij.ne' h2
  · exact hjk.ne h2

/-- The universal diagram on the natural numbers, moved by one step. -/
theorem universal_restrict_succ (n : ℕ) :
    ((universal ℕ).restrict (Monotone.functor fun _ _ => Nat.succ_le_succ)).obj n = ⟨n + 1⟩ :=
  rfl

end Universal

section Discrete

variable {P : Type u'} [Category.{v'} P] {D : Type u} [Category.{v} D]

/-- The functor that a homotopy coherent diagram in an ordinary category gives. -/
noncomputable def toOrdinaryFunctor (F : CoherentFunctor P (DiscreteHoms D)) : P ⥤ D where
  obj p := (F.obj p).obj
  map f := F.arrow f
  map_id p := F.arrow_id p
  map_comp f g := by
    obtain ⟨e, h1, h0⟩ := F.exists_homotopy_arrow_comp f g
    exact (homEquiv' _ _).injective (h1.symm.trans h0)

/-- There are paths only to later vertices. -/
theorem index_le_of_path {n : ℕ} {i j : ULift.{v} (Fin (n + 1))} {k : SimplexCategoryᵒᵖ}
    (c : (thickeningPaths i j).obj k) : i.down ≤ j.down :=
  SimplicialThickening.Path.le (i := i) (j := j) (ComposableArrows.obj' c 0)

/-- An ordinary functor as a homotopy coherent diagram in an ordinary category. -/
def ofOrdinaryFunctor (G : P ⥤ D) : CoherentFunctor P (DiscreteHoms D) where
  obj p := ⟨G.obj p⟩
  map σ i j := { app k := ↾fun c => G.map (σ.map (homOfLE (index_le_of_path c))) }
  map_id σ i := by
    ext k x
    exact (congrArg G.map (σ.map_id _)).trans (G.map_id _)
  map_comp σ i j k := by
    ext l x
    exact (congrArg G.map (σ.map_comp _ _)).trans (G.map_comp _ _)
  map_reindex θ σ i j := rfl

/-- The vertices of a discrete mapping space are its maps. -/
theorem homEquiv'_discrete {X Y : DiscreteHoms D} (f : X ⟶ Y) : homEquiv' X Y f = f :=
  (SSet.unitHomEquiv (DiscreteHoms.homSet X Y)).apply_symm_apply f

theorem toOrdinaryFunctor_ofOrdinaryFunctor (G : P ⥤ D) :
    toOrdinaryFunctor (ofOrdinaryFunctor G) = G := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun p q f => heq_of_eq ?_
  exact (homEquiv' _ _).symm_apply_eq.2 (homEquiv'_discrete _).symm

theorem map_app_eq (F : CoherentFunctor P (DiscreteHoms D)) {n : ℕ} (σ : ComposableArrows P n)
    {i j : ULift.{v} (Fin (n + 1))} {k : SimplexCategoryᵒᵖ} (c : (thickeningPaths i j).obj k) :
    (F.map σ i j).app k c = F.arrow (σ.map (homOfLE (index_le_of_path c))) := by
  let p : SimplicialThickening.mk i ⟶ SimplicialThickening.mk j :=
    (c : ComposableArrows (SimplicialThickening.mk i ⟶ SimplicialThickening.mk j) k.unop.len).obj 0
  have h1 : F.chainMap σ i.down j.down (index_le_of_path c) =
      (underlying (F.chainFunctor σ)).map p :=
    (F.underlying_chainFunctor σ (index_le_of_path c)).symm.trans <|
      map_underlying_eq_of_hom (DiscreteHoms.isConstantOnEdges_id D) (F.chainFunctor σ) ⟨⟨⟨by
        rintro t (rfl | rfl)
        · exact p.left
        · exact p.right⟩⟩⟩
  have h2 : homEquiv' (SimplicialThickening.mk i) (SimplicialThickening.mk j) p =
      (thickeningPaths i j).map (SimplexCategory.const ⦋0⦌ k.unop 0).op c :=
    ComposableArrows.ext₀ rfl
  refine Eq.trans ?_ ((F.arrow_map σ (index_le_of_path c)).trans h1).symm
  refine ((underlying_map (F.chainFunctor σ) p).trans ((homEquiv' _ _).symm_apply_eq.2 ?_)).symm
  refine (congrArg ((F.map σ i j).app _) h2).trans ?_
  exact (NatTrans.naturality_apply (F.map σ i j) (SimplexCategory.const ⦋0⦌ k.unop 0).op c).trans
    (homEquiv'_discrete _).symm

theorem ofOrdinaryFunctor_toOrdinaryFunctor (F : CoherentFunctor P (DiscreteHoms D)) :
    ofOrdinaryFunctor (toOrdinaryFunctor F) = F := by
  have h : @(ofOrdinaryFunctor (toOrdinaryFunctor F)).map = @F.map := by
    funext n σ i j
    ext k c
    exact (map_app_eq F σ c).symm
  exact (mk.injEq (ofOrdinaryFunctor (toOrdinaryFunctor F)).obj _ _ _ _ F.obj _ F.map_id F.map_comp
    F.map_reindex).mpr ⟨rfl, heq_of_eq h⟩

/-- Homotopy coherent diagrams in an ordinary category are the same as functors. -/
noncomputable def equivFunctor : CoherentFunctor P (DiscreteHoms D) ≃ (P ⥤ D) where
  toFun := toOrdinaryFunctor
  invFun := ofOrdinaryFunctor
  left_inv := ofOrdinaryFunctor_toOrdinaryFunctor
  right_inv := toOrdinaryFunctor_ofOrdinaryFunctor

end Discrete

end Published3.CoherentFunctor
