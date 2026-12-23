/-
Tests for homotopy coherent limits.
-/
import Canon.InfinityCat.CoherentNerve
import Canon.Lemmas.InfinityCat.CoherentTriangle
import Canon.Published3.HomotopyCoherent.CoherentLimit
import Mathlib.CategoryTheory.IsConnected
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for homotopy coherent limits
-/

namespace Published3.CoherentFunctor

universe u v w v' u'

open CategoryTheory MonoidalCategory SimplicialCategory Opposite Simplicial
open CartesianMonoidalCategory CoherentNerve

/-! ### Paths -/

section Paths

variable {J K L : Type u} [LinearOrder J] [LinearOrder K] [LinearOrder L]

/-- The elements of the `l`-th path of a simplex of paths. -/
def thickeningPaths.elements {i j : J} {k : SimplexCategoryᵒᵖ} (c : (thickeningPaths i j).obj k)
    (l : Fin (k.unop.len + 1)) : Set J :=
  (Functor.obj (D := SimplicialThickening.mk i ⟶ SimplicialThickening.mk j) c l).I

/-- Simplices of paths are determined by the elements of their paths. -/
theorem thickeningPaths.ext {i j : J} {k : SimplexCategoryᵒᵖ}
    {c c' : (thickeningPaths i j).obj k} (h : ∀ l, elements c l = elements c' l) : c = c' := by
  refine CategoryTheory.Functor.ext (F := (c : Fin (k.unop.len + 1) ⥤
    (SimplicialThickening.mk i ⟶ SimplicialThickening.mk j))) (G := c')
      (fun l => SimplicialThickening.Path.ext (h l)) fun _ _ _ => ?_
  exact InducedCategory.homEquiv.injective (Subsingleton.elim _ _)

theorem thickeningPaths.elements_eq {i j : J} (h : ∀ t, i ≤ t → t ≤ j → t = i ∨ t = j)
    {k : SimplexCategoryᵒᵖ} (c : (thickeningPaths i j).obj k) (l : Fin (k.unop.len + 1)) :
    elements c l = {i, j} := by
  let p := Functor.obj (D := SimplicialThickening.mk i ⟶ SimplicialThickening.mk j) c l
  refine Set.Subset.antisymm (fun t ht => h t (p.left_le t ht) (p.le_right t ht)) ?_
  rintro t (rfl | rfl)
  · exact p.left
  · exact p.right

/-- Between neighbouring elements there is one path. -/
theorem thickeningPaths.subsingleton {i j : J} (h : ∀ t, i ≤ t → t ≤ j → t = i ∨ t = j)
    (k : SimplexCategoryᵒᵖ) : Subsingleton ((thickeningPaths i j).obj k) :=
  ⟨fun c c' => thickeningPaths.ext fun l => (elements_eq h c l).trans (elements_eq h c' l).symm⟩

theorem conePaths.map_comp (f : J →o K) (g : K →o L) (i : J) :
    conePaths.map (g.comp f) i = conePaths.map f i ≫ conePaths.map g (f i) := by
  ext k c
  refine thickeningPaths.ext fun l => ?_
  change (g.comp f).withBotMap '' _ = g.withBotMap '' (f.withBotMap '' _)
  rw [Set.image_image]
  refine Set.image_congr' fun t => ?_
  cases t <;> rfl

theorem conePaths.map_comp_app (f : J →o K) (i j : J) {k : SimplexCategoryᵒᵖ}
    (c : (conePaths i).obj k) (e : (thickeningPaths i j).obj k) :
    (conePaths.map f j).app k ((conePaths.comp i j).app k (c, e)) =
      (conePaths.comp (f i) (f j)).app k
        ((conePaths.map f i).app k c, (thickeningPaths.map f i j).app k e) := by
  refine thickeningPaths.ext fun l => ?_
  change f.withBotMap '' (_ ∪ WithBot.coeOrderHom.toOrderHom '' _) =
    f.withBotMap '' _ ∪ WithBot.coeOrderHom.toOrderHom '' (f '' _)
  rw [Set.image_union, Set.image_image, Set.image_image]
  rfl

theorem conePaths.comp_self {i : J} {k : SimplexCategoryᵒᵖ} (c : (conePaths i).obj k)
    (e : (thickeningPaths i i).obj k) : (conePaths.comp i i).app k (c, e) = c := by
  refine thickeningPaths.ext fun l => Set.union_eq_left.2 ?_
  let p := Functor.obj (D := SimplicialThickening.mk i ⟶ SimplicialThickening.mk i) e l
  let q := Functor.obj (D := SimplicialThickening.mk (⊥ : WithBot J) ⟶
    SimplicialThickening.mk (i : WithBot J)) c l
  rintro _ ⟨t, ht, rfl⟩
  rw [le_antisymm (p.le_right t ht) (p.left_le t ht)]
  exact q.right

/-- The path from the added element to `i` that leaves out all elements between. -/
def conePaths.straight (i : J) (k : SimplexCategoryᵒᵖ) : (conePaths i).obj k :=
  (Functor.const (Fin (k.unop.len + 1))).obj (edgePath (⊥ : WithBot J) (i : WithBot J) bot_le)

/-- There is one path from the added element to the first one. -/
theorem conePaths.eq_straight {n : ℕ} {k : SimplexCategoryᵒᵖ}
    (c : (conePaths (⟨0⟩ : ULift.{u} (Fin (n + 1)))).obj k) : c = conePaths.straight _ k := by
  have := thickeningPaths.subsingleton (i := (⊥ : WithBot (ULift.{u} (Fin (n + 1)))))
    (j := ((⟨0⟩ : ULift.{u} (Fin (n + 1))) : WithBot (ULift.{u} (Fin (n + 1))))) (fun t _ h => by
      match t with
      | ⊥ => exact Or.inl rfl
      | .some t => exact Or.inr (le_antisymm h (WithBot.coe_le_coe.2 (Fin.zero_le t.down)))) k
  exact Subsingleton.elim _ _

end Paths

/-! ### The values of a cone -/

section Values

variable {P : Type u'} [Category.{v'} P] {I : Type u} [Category.{v} I]
  {F : CoherentFunctor P (SimplicialObject (I ⥤ Type (max u w)))} {d : I} {K : SSet.{max u w}}

/-- The value of a cone at an object `p` of the shape. -/
def ConeFamily.leg (x : ConeFamily F d K) (p : P) : K ⟶ (F.diagram p).obj d :=
  lift (SSet.const (conePaths.straight _ _)) (𝟙 K) ≫ x (ComposableArrows.mk₀ p) ⟨0⟩

theorem ConeFamily.app_congr (x : ConeFamily F d K) {n : ℕ} {σ τ : ComposableArrows P n}
    (h : σ = τ) (i k z) : (x σ i).app k z ≍ (x τ i).app k z := by
  rw [h]

/-- The values of a coherent cone at the vertices of a chain. -/
theorem ConeFamily.IsCoherent.app_straight {x : ConeFamily F d K} (hx : x.IsCoherent) {n : ℕ}
    (σ : ComposableArrows P n) (i : ULift.{max u w} (Fin (n + 1))) (k : SimplexCategoryᵒᵖ)
    (s : K.obj k) :
    (x σ i).app k (conePaths.straight i k, s) = (x.leg (σ.obj i.down)).app k s := by
  let θ : Fin 1 →o Fin (n + 1) := ⟨fun _ => i.down, fun _ _ _ => le_rfl⟩
  have h : θ.monotone.functor ⋙ σ = ComposableArrows.mk₀ (σ.obj i.down) :=
    ComposableArrows.ext₀ rfl
  have h1 : (conePaths.map (OrderHom.uliftMap.{0, 0, max u w, max u w} θ) ⟨0⟩).app k
      (conePaths.straight _ k) = conePaths.straight i k :=
    thickeningPaths.ext fun l => Set.image_pair _ _ _
  refine Eq.trans ?_ (eq_of_heq (x.app_congr h ⟨0⟩ k (conePaths.straight _ k, s)))
  refine Eq.trans ?_ (congrArg (fun g : conePaths (⟨0⟩ : ULift.{max u w} (Fin 1)) ⊗ K ⟶
    (F.diagram (σ.obj i.down)).obj d => g.app k (conePaths.straight _ k, s)) (hx.1 θ σ ⟨0⟩)).symm
  exact congrArg (fun c => (x σ i).app k (c, s)) h1.symm

/-- A simplicial operator composes the values of a cone with a map of standard simplices. -/
theorem leg_limObj_map {k k' : SimplexCategoryᵒᵖ} (f : k ⟶ k') (x : (F.limObj d).obj k) (p : P) :
    ((F.limObj d).map f x).1.leg p = SSet.stdSimplex.map f.unop ≫ x.1.leg p :=
  rfl

/-- A morphism of `I` composes the values of a cone with the maps of the diagrams. -/
theorem leg_lim_map {d' : I} (f : d ⟶ d') {k : SimplexCategoryᵒᵖ} (x : (F.lim.obj d).obj k)
    (p : P) :
    ConeFamily.leg ((F.lim.map f).app k x).1 p = ConeFamily.leg x.1 p ≫ (F.diagram p).map f :=
  rfl

/-- The comparison map keeps the values of a cone. -/
theorem leg_limRestrict {Q : Type u'} [Category.{v'} Q] (G : Q ⥤ P) {k : SimplexCategoryᵒᵖ}
    (x : (F.lim.obj d).obj k) (q : Q) :
    ConeFamily.leg (((F.limRestrict G).app d).app k x).1 q = ConeFamily.leg x.1 (G.obj q) := by
  ext l s
  exact ConeFamily.IsCoherent.app_straight x.2 (ComposableArrows.mk₀ q ⋙ G) ⟨0⟩ l s

theorem limRestrict_id : F.limRestrict (𝟭 P) = 𝟙 F.lim :=
  rfl

theorem limRestrict_comp {Q R : Type u'} [Category.{v'} Q] [Category.{v'} R] (G : Q ⥤ P)
    (H : R ⥤ Q) : F.limRestrict (H ⋙ G) = F.limRestrict G ≫ (F.restrict G).limRestrict H :=
  rfl

end Values

/-! ### Constant diagrams -/

/-- The constant diagram with the value `X`. -/
def constant (P : Type u') [Category.{v'} P] {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (X : C) : CoherentFunctor P C where
  obj _ := X
  map _ _ _ := toUnit _ ≫ eId SSet X
  map_id _ _ := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ eId SSet X)
    (toUnit_unique _ (𝟙 _))) |>.trans (Category.id_comp _)
  map_comp σ i j k := by
    have h : (eId SSet X ⊗ₘ eId SSet X) ≫ sHomComp X X X = (λ_ (𝟙_ SSet)).hom ≫ eId SSet X := by
      have := e_id_comp SSet X X
      rw [Iso.inv_comp_eq, Category.comp_id] at this
      rw [tensorHom_def', Category.assoc, sHomComp, this, leftUnitor_naturality]
    rw [← tensorHom_comp_tensorHom, Category.assoc, h, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ eId SSet X) (toUnit_unique _ _)
  map_reindex θ σ i j := by
    rw [← Category.assoc]
    exact congrArg (· ≫ eId SSet X) (toUnit_unique _ _)

/-- The simplicial diagram on one object with the discrete value `S`. -/
abbrev discrete (S : Type) : SimplicialObject (Discrete PUnit.{1} ⥤ Type) :=
  (Functor.const _).obj ((Functor.const _).obj S)

instance (k : SimplexCategoryᵒᵖ) : Subsingleton ((Δ[0] : SSet.{u}).obj k) :=
  ⟨fun _ _ => SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)⟩

/-- A map from the paths to `i` to a discrete simplicial set is constant. -/
theorem conePaths.app_eq {J : Type} [LinearOrder J] (i : J) {S : Type}
    (g : conePaths i ⊗ Δ[0] ⟶ (SimplicialObject.const _).obj S) {k k' : SimplexCategoryᵒᵖ}
    (c : (conePaths i).obj k) (s : Δ[0].obj k) (s' : Δ[0].obj k') :
    g.app k (c, s) = g.app k' (conePaths.straight i _, s') := by
  have key {k k' : SimplexCategoryᵒᵖ} (φ : k ⟶ k') (z : (conePaths i ⊗ Δ[0]).obj k) :
    g.app k' ((conePaths i ⊗ Δ[0]).map φ z) = g.app k z := NatTrans.naturality_apply g φ z
  let p := Functor.obj (D := SimplicialThickening.mk ⊥ ⟶ SimplicialThickening.mk (i : WithBot J))
    c 0
  let e : (conePaths i).obj (op ⦋1⦌) := ComposableArrows.mk₁
    (X₀ := edgePath (⊥ : WithBot J) (i : WithBot J) bot_le) (X₁ := p) ⟨⟨⟨by
      rintro t (rfl | rfl)
      exacts [p.left, p.right]⟩⟩⟩
  let t : Δ[0].obj (op ⦋1⦌) := SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  have h0 := key (SimplexCategory.const ⦋0⦌ k.unop 0).op (c, s)
  have h1 := key (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (e, t)
  have h2 := key (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (e, t)
  have h3 := key (SimplexCategory.const ⦋0⦌ k'.unop 0).op (conePaths.straight i _, s')
  rw [← h0, ← h3]
  refine Eq.trans ?_ (h1.trans (h2.symm.trans ?_))
  · exact congrArg _ (Prod.ext (ComposableArrows.ext₀ rfl) (Subsingleton.elim _ _))
  · exact congrArg _ (Prod.ext (ComposableArrows.ext₀ rfl) (Subsingleton.elim _ _))

/-- The homotopy coherent limit of a constant diagram of sets over a connected category has the
elements of this set as its vertices. -/
theorem card_limObj_constant (P : Type) [SmallCategory P] [IsConnected P] (S : Type) :
    Nat.card (((constant P (discrete S)).limObj ⟨⟨⟩⟩).obj (op ⦋0⦌)) = Nat.card S := by
  let F := constant P (discrete S)
  let f : S → (F.limObj ⟨⟨⟩⟩).obj (op ⦋0⦌) := fun s =>
    ⟨fun _ _ _ => { app _ := ↾fun _ => s }, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩
  let o : Δ[0].obj (op ⦋0⦌) := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  obtain ⟨p⟩ : Nonempty P := inferInstance
  refine (Nat.card_eq_of_bijective f ⟨fun s t h => ?_, fun x => ?_⟩).symm
  · exact congrArg (fun x => (x.1 (ComposableArrows.mk₀ p) ⟨0⟩).app (op ⦋0⦌)
      (conePaths.straight _ _, o)) h
  · let y {n : ℕ} (σ : ComposableArrows P n) (i : ULift.{0} (Fin (n + 1))) :
      conePaths i ⊗ Δ[0] ⟶ (SimplicialObject.const _).obj S := x.1 σ i
    let v (p : P) : S := (x.1.leg p).app _ o
    have h1 {n : ℕ} (σ : ComposableArrows P n) (i : ULift.{0} (Fin (n + 1))) (k c s) :
        (y σ i).app k (c, s) = v (σ.obj i.down) :=
      (conePaths.app_eq i (y σ i) c s o).trans (x.2.app_straight σ i _ o)
    have h2 {p q : P} (g : p ⟶ q) : v p = v q := by
      let e : (thickeningPaths (⟨0⟩ : ULift.{0} (Fin 2)) ⟨1⟩).obj (op ⦋0⦌) :=
        (Functor.const (Fin 1)).obj (edgePath _ _ (Fin.zero_le _))
      have h := x.2.2 (ComposableArrows.mk₁ g) ⟨0⟩ ⟨1⟩ (conePaths.straight _ _) e o
      exact (h1 _ ⟨0⟩ _ _ _).symm.trans (h.symm.trans (h1 _ ⟨1⟩ _ _ _))
    refine ⟨v p, Subtype.ext ?_⟩
    funext n σ i
    ext k ⟨c, s⟩
    exact (constant_of_preserves_morphisms v (fun _ _ => h2) p _).trans (h1 σ i k c s).symm

/-! ### The limit over an arrow -/

section Interval

/-- The element `i` of `{0, 1}`, in this set with a least element added. -/
abbrev two (i : Fin 2) : WithBot (ULift.{u} (Fin 2)) :=
  ((⟨i⟩ : ULift.{u} (Fin 2)) : WithBot (ULift.{u} (Fin 2)))

theorem eq_two (t : WithBot (ULift.{u} (Fin 2))) : t = ⊥ ∨ t = two 0 ∨ t = two 1 := by
  match t with
  | ⊥ => exact Or.inl rfl
  | .some ⟨0⟩ => exact Or.inr (Or.inl rfl)
  | .some ⟨1⟩ => exact Or.inr (Or.inr rfl)

/-- The path from the added element to `1` that leaves out `0`. -/
abbrev shortPath : SimplicialThickening.mk (⊥ : WithBot (ULift.{u} (Fin 2))) ⟶
    SimplicialThickening.mk (two.{u} 1) :=
  edgePath ⊥ (two 1) bot_le

/-- The path from the added element to `1` through `0`. -/
abbrev longPath : SimplicialThickening.mk (⊥ : WithBot (ULift.{u} (Fin 2))) ⟶
    SimplicialThickening.mk (two.{u} 1) :=
  edgePath ⊥ (two 0) bot_le ≫
    edgePath (two 0) (two 1) (WithBot.coe_le_coe.2 (Fin.zero_le (1 : Fin 2)))

/-- The short path is part of the long one. -/
def shortToLong : shortPath.{u} ⟶ longPath :=
  ⟨⟨⟨by
    rintro t (rfl | rfl)
    exacts [Or.inl (Or.inl rfl), Or.inr (Or.inr rfl)]⟩⟩⟩

theorem two_zero_notMem : two.{u} 0 ∉ shortPath.{u}.I := by
  rintro (h | h)
  · exact WithBot.coe_ne_bot h
  · exact absurd (congrArg ULift.down (WithBot.coe_injective h)) (by decide)

open Classical in
/-- The paths from the added element to `1` form an interval: its first end leaves out `0`, and its
second end passes through `0`. -/
noncomputable def segment : (Δ[1] : SSet.{u}) ≅ conePaths (⟨1⟩ : ULift.{u} (Fin 2)) where
  hom := SSet.yonedaEquiv.symm (ComposableArrows.mk₁ shortToLong)
  inv :=
    { app k := ↾fun c => SSet.stdSimplex.objEquiv.symm
        (pathIndicator (two.{u} 0) (i := .mk ⊥) (j := .mk (two 1)) (m := k.unop.len) c)
      naturality _ _ _ := rfl }
  hom_inv_id := by
    ext k t
    change SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv t ≫
      pathIndicator (two.{u} 0) (ComposableArrows.mk₁ shortToLong.{u})) = t
    have h : two.{u} 0 ∈ longPath.{u}.I := Or.inl (Or.inr rfl)
    rw [pathIndicator_mk₁ _ _ two_zero_notMem h, Category.comp_id, Equiv.symm_apply_apply]
  inv_hom_id := by
    ext k c
    refine thickeningPaths.ext fun l => ?_
    change ((ComposableArrows.mk₁ shortToLong.{u}).obj
      (if two.{u} 0 ∈ thickeningPaths.elements c l then 1 else 0)).I = _
    let p := Functor.obj (D := SimplicialThickening.mk ⊥ ⟶ SimplicialThickening.mk (two 1)) c l
    split_ifs with h
    · refine Set.ext fun t => ⟨?_, fun _ => ?_⟩
      · rintro ((rfl | rfl) | (rfl | rfl))
        exacts [p.left, h, h, p.right]
      · rcases eq_two t with rfl | rfl | rfl
        exacts [Or.inl (Or.inl rfl), Or.inl (Or.inr rfl), Or.inr (Or.inr rfl)]
    · refine Set.ext fun t => ⟨?_, fun ht => ?_⟩
      · rintro (rfl | rfl)
        exacts [p.left, p.right]
      · rcases eq_two t with rfl | rfl | rfl
        exacts [Or.inl rfl, absurd ht h, Or.inr rfl]

theorem segment_one {k : SimplexCategoryᵒᵖ}
    (e : (thickeningPaths (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩).obj k) :
    segment.{u}.hom.app k (SSet.stdSimplex.const 1 1 k) =
      (conePaths.comp (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩).app k (conePaths.straight _ k, e) := by
  have h (t : ULift.{u} (Fin 2)) : (⟨0⟩ : ULift.{u} (Fin 2)) ≤ t → t ≤ (⟨1⟩ : ULift.{u} (Fin 2)) →
      t = ⟨0⟩ ∨ t = ⟨1⟩ := by
    match t with
    | ⟨0⟩ => exact fun _ _ => Or.inl rfl
    | ⟨1⟩ => exact fun _ _ => Or.inr rfl
  refine thickeningPaths.ext fun l => ?_
  change _ = _ ∪ _ '' thickeningPaths.elements e l
  rw [thickeningPaths.elements_eq h, Set.image_pair]
  rfl

end Interval

section Chain

variable {I : Type u} [Category.{v} I] {m : ℕ}
  {F : CoherentFunctor (Fin (m + 1)) (SimplicialObject (I ⥤ Type (max u w)))}
  {d : I} {K : SSet.{max u w}}

/-- The chain of all elements of `{0, …, m}`. -/
abbrev wholeChain (m : ℕ) : ComposableArrows (Fin (m + 1)) m :=
  𝟭 (Fin (m + 1))

/-- A chain in `{0, …, m}` as a monotone map. -/
def chainOrderHom {n : ℕ} (σ : ComposableArrows (Fin (m + 1)) n) : Fin (n + 1) →o Fin (m + 1) :=
  ⟨σ.obj, fun _ _ h => leOfHom (σ.map (homOfLE h))⟩

variable (F d K) in
/-- The maps of a cone for the chain of all elements of `{0, …, m}`. -/
abbrev TopFamily : Type (max u w) :=
  ∀ j : ULift.{max u w} (Fin (m + 1)), conePaths j ⊗ K ⟶ (F.diagram j.down).obj d

/-- The family whose maps for the chain of all elements are given. -/
def TopFamily.extend (y : TopFamily F d K) : ConeFamily F d K :=
  fun _ σ i => conePaths.map (chainOrderHom σ).uliftMap i ▷ K ≫ y ((chainOrderHom σ).uliftMap i)

theorem TopFamily.extend_wholeChain (y : TopFamily F d K) (j : ULift.{max u w} (Fin (m + 1))) :
    y.extend (wholeChain m) j = y j := by
  have h : conePaths.map
      (OrderHom.uliftMap.{0, 0, max u w, max u w} (OrderHom.id (α := Fin (m + 1)))) j =
        𝟙 (conePaths j) := by
    ext k c
    refine thickeningPaths.ext fun l => (Set.image_congr' fun t => ?_).trans (Set.image_id _)
    cases t <;> rfl
  exact (congrArg (· ▷ K ≫ y j) h).trans ((congrArg (· ≫ y j) (id_whiskerRight _ _)).trans
    (Category.id_comp _))

/-- A coherent cone is determined by its maps for the chain of all elements. -/
theorem ConeFamily.IsCoherent.eq_extend {x : ConeFamily F d K} (hx : x.IsCoherent) :
    x = TopFamily.extend fun j => x (wholeChain m) j :=
  funext₃ fun _ σ i => hx.1 (chainOrderHom σ) (wholeChain m) i

theorem act_reindex {P : Type u'} [Category.{v'} P]
    (F : CoherentFunctor P (SimplicialObject (I ⥤ Type (max u w)))) {m n : ℕ}
    (θ : Fin (m + 1) →o Fin (n + 1)) (σ : ComposableArrows P n)
    {i j : ULift.{max u w} (Fin (m + 1))} {k : SimplexCategoryᵒᵖ}
    (e : (thickeningPaths i j).obj k) :
    F.act (θ.monotone.functor ⋙ σ) e = F.act σ ((thickeningPaths.map θ.uliftMap i j).app k e) :=
  congrArg (fun g => Functor.HomObj.app (g.app k e) k (𝟙 k)) (F.map_reindex θ σ i j)

theorem act_self {P : Type u'} [Category.{v'} P]
    (F : CoherentFunctor P (SimplicialObject (I ⥤ Type (max u w)))) {n : ℕ}
    (σ : ComposableArrows P n) {i : ULift.{max u w} (Fin (n + 1))} {k : SimplexCategoryᵒᵖ}
    (e : (thickeningPaths i i).obj k) : F.act σ e = 𝟙 _ := by
  have := thickeningPaths.subsingleton (fun t h h' => Or.inl (le_antisymm h' h)) k (i := i) (j := i)
  have h : e = (eId SSet (SimplicialThickening.mk i)).app k PUnit.unit := Subsingleton.elim _ _
  rw [h]
  exact congrArg (fun g : 𝟙_ SSet ⟶ sHom (F.obj (σ.obj i.down)) (F.obj (σ.obj i.down)) =>
    Functor.HomObj.app (g.app k PUnit.unit) k (𝟙 k)) (F.map_id σ i)

/-- The family is coherent if the given maps are compatible with the maps and homotopies of the
diagram for the chain of all elements. -/
theorem TopFamily.isCoherent_extend (y : TopFamily F d K)
    (hy : ∀ i j k (c : (conePaths i).obj k) (e : (thickeningPaths i j).obj k) (s : K.obj k),
      (y j).app k ((conePaths.comp i j).app k (c, e), s) =
        (F.act (wholeChain m) e).app d ((y i).app k (c, s))) :
    y.extend.IsCoherent := by
  refine ⟨fun m' n θ σ i => ?_, fun n σ i j k c e s => ?_⟩
  · let τ := OrderHom.uliftMap.{0, 0, max u w, max u w} θ
    let ρ := OrderHom.uliftMap.{0, 0, max u w, max u w} (chainOrderHom σ)
    refine (congrArg (· ▷ K ≫ y (ρ (τ i))) (conePaths.map_comp τ ρ i)).trans ?_
    exact (congrArg (· ≫ y (ρ (τ i))) (comp_whiskerRight (conePaths.map τ i)
      (conePaths.map ρ (τ i)) K)).trans (Category.assoc _ _ _)
  · let ρ := OrderHom.uliftMap.{0, 0, max u w, max u w} (chainOrderHom σ)
    refine (congrArg (fun z => (y (ρ j)).app k (z, s)) (conePaths.map_comp_app ρ i j c e)).trans ?_
    exact (hy _ _ k _ _ s).trans (congrArg
      (fun g => g.app d ((y (ρ i)).app k ((conePaths.map ρ i).app k c, s)))
        (F.act_reindex (chainOrderHom σ) (wholeChain m) e).symm)

end Chain

section Arrow

variable {I : Type u} [Category.{v} I]
  {F : CoherentFunctor (Fin 2) (SimplicialObject (I ⥤ Type (max u w)))} {d : I}
  {K : SSet.{max u w}}

/-- The homotopy of a cone over an arrow. -/
noncomputable def ConeFamily.homotopy (x : ConeFamily F d K) : Δ[1] ⊗ K ⟶ (F.diagram 1).obj d :=
  segment.{max u w}.hom ▷ K ≫ x (wholeChain 1) ⟨1⟩

/-- The homotopy coherent limit of an arrow is its mapping path space: a cone consists of a map to
the first object and of a homotopy of maps to the second object that ends at the composite of the
first map with the arrow. -/
theorem bijOn_isCoherent :
    Set.BijOn (fun x : ConeFamily F d K => (x.leg 0, x.homotopy)) {x | x.IsCoherent}
      {p | ∀ k (e : (thickeningPaths (⟨0⟩ : ULift.{max u w} (Fin 2)) ⟨1⟩).obj k) (s : K.obj k),
        p.2.app k (SSet.stdSimplex.const 1 1 k, s) =
          (F.act (wholeChain 1) e).app d (p.1.app k s)} := by
  refine ⟨fun x hx k e s => ?_, fun x hx y hy h => ?_, fun p hp => ?_⟩
  · refine (congrArg (fun c => (x (wholeChain 1) ⟨1⟩).app k (c, s)) (segment_one e)).trans ?_
    exact (hx.2 _ ⟨0⟩ ⟨1⟩ (conePaths.straight _ k) e s).trans
      (congrArg (fun z => (F.act (wholeChain 1) e).app d z) (hx.app_straight _ ⟨0⟩ k s))
  · refine hx.eq_extend.trans (Eq.trans ?_ hy.eq_extend.symm)
    refine congrArg TopFamily.extend (funext fun j => ?_)
    match j with
    | ⟨0⟩ =>
      ext k ⟨c, s⟩
      obtain rfl := conePaths.eq_straight c
      exact (hx.app_straight (wholeChain 1) ⟨0⟩ k s).trans
        ((congrArg (fun g : K ⟶ (F.diagram 0).obj d => g.app k s) (congrArg Prod.fst h)).trans
          (hy.app_straight (wholeChain 1) ⟨0⟩ k s).symm)
    | ⟨1⟩ => exact (cancel_epi (segment.{max u w}.hom ▷ K)).1 (congrArg Prod.snd h)
  · let y : TopFamily F d K := fun j => match j with
      | ⟨0⟩ => snd _ _ ≫ p.1
      | ⟨1⟩ => segment.inv ▷ K ≫ p.2
    have hy : y.extend.IsCoherent := by
      refine y.isCoherent_extend fun i j k c e s => ?_
      match i, j, c, e with
      | ⟨0⟩, ⟨0⟩, c, e =>
        exact (congrArg (fun g : (F.obj 0).obj k ⟶ (F.obj 0).obj k => g.app d (p.1.app k s))
          (F.act_self (wholeChain 1) e)).symm
      | ⟨0⟩, ⟨1⟩, c, e =>
        have h : segment.inv.app k ((conePaths.comp (⟨0⟩ : ULift.{max u w} (Fin 2)) ⟨1⟩).app k
            (c, e)) = SSet.stdSimplex.const 1 1 k := by
          rw [conePaths.eq_straight c, ← segment_one]
          exact ConcreteCategory.congr_hom (NatTrans.congr_app segment.hom_inv_id k) _
        exact (congrArg (fun t => p.2.app k (t, s)) h).trans (hp k e s)
      | ⟨1⟩, ⟨1⟩, c, e =>
        exact (congrArg (fun c => (y ⟨1⟩).app k (c, s)) (conePaths.comp_self c e)).trans
          (congrArg (fun g : (F.obj 1).obj k ⟶ (F.obj 1).obj k => g.app d ((y ⟨1⟩).app k (c, s)))
            (F.act_self (wholeChain 1) e)).symm
      | ⟨1⟩, ⟨0⟩, c, e =>
        exact absurd (SimplicialThickening.Path.le (i := (⟨1⟩ : ULift.{max u w} (Fin 2)))
          (j := ⟨0⟩) (ComposableArrows.obj' e 0)) (by decide)
    refine ⟨y.extend, hy, Prod.ext ?_ ?_⟩
    · ext k s
      exact (hy.app_straight (wholeChain 1) ⟨0⟩ k s).symm.trans
        (congrArg (fun g : conePaths _ ⊗ K ⟶ (F.diagram 0).obj d =>
          g.app k (conePaths.straight _ k, s)) (y.extend_wholeChain ⟨0⟩))
    · exact (congrArg (segment.hom ▷ K ≫ ·) (y.extend_wholeChain ⟨1⟩)).trans
        (Iso.hom_inv_id_assoc (whiskerRightIso segment K) p.2)

end Arrow

end Published3.CoherentFunctor
