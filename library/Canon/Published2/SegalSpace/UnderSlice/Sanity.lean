import Canon.HigherCat.SegalSpace
import Canon.Lemmas.HigherCat.DiscreteMapSpace
import Canon.Lemmas.HigherCat.LoopDelooping
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.HigherCat.PathHom
import Canon.Published2.SegalSpace.UnderSlice
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Comma.Over.Basic

namespace Published2.SegalSpaceUnderSanity

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  Published2.SegalSpace

/-! ### Arrows between two points -/

section Arrows

theorem pair_fst {P A B : SSet.{u}} (p : P ⟶ pathSpace A) (q : P ⟶ pathSpace B) :
    pathSpace.pair p q ≫ (ihom Δ[1]).map (fst A B) = p := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, pathSpace.pair, MonoidalClosed.uncurry_curry, lift_fst]

theorem pair_snd {P A B : SSet.{u}} (p : P ⟶ pathSpace A) (q : P ⟶ pathSpace B) :
    pathSpace.pair p q ≫ (ihom Δ[1]).map (snd A B) = q := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, pathSpace.pair, MonoidalClosed.uncurry_curry, lift_snd]

theorem pair_eta {P A B : SSet.{u}} (p : P ⟶ pathSpace (A ⊗ B)) :
    pathSpace.pair (p ≫ (ihom Δ[1]).map (fst A B)) (p ≫ (ihom Δ[1]).map (snd A B)) = p := by
  apply MonoidalClosed.uncurry_injective
  rw [pathSpace.pair, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_right,
    MonoidalClosed.uncurry_natural_right, ← comp_lift, lift_fst_snd, Category.comp_id]

/-- A homotopy fibre can be taken in two steps. -/
noncomputable def fibreIso {A B Z : SSet.{u}} (s : A ⟶ Z) (t : A ⟶ B) (x : Δ[0] ⟶ Z)
    (y : Δ[0] ⟶ B) :
    hoPullback (hoPullback.fst s x ≫ t) y ≅ hoPullback (lift s t) (lift x y) where
  hom := hoPullback.mk (hoPullback.fst _ _ ≫ hoPullback.fst _ _) (hoPullback.snd _ _)
    (pathSpace.pair (hoPullback.fst _ _ ≫ hoPullback.path _ _) (hoPullback.path _ _))
    (by
      rw [pathSpace.pair_ev, comp_lift, Category.assoc, Category.assoc, Category.assoc,
        hoPullback.condition₀, ← hoPullback.condition₀ _ y])
    (by
      rw [pathSpace.pair_ev, comp_lift, Category.assoc, ← hoPullback.condition₁,
        ← hoPullback.condition₁, ← Category.assoc]
      exact congrArg (fun u => lift (u ≫ x) _) SSet.stdSimplex.ext₀)
  inv := hoPullback.mk
    (hoPullback.mk (hoPullback.fst _ _) (hoPullback.snd _ _)
      (hoPullback.path _ _ ≫ (ihom Δ[1]).map (fst _ _))
      (by rw [Category.assoc, pathSpace.map_ev, ← Category.assoc, ← hoPullback.condition₀,
            Category.assoc, lift_fst])
      (by rw [Category.assoc, pathSpace.map_ev, ← Category.assoc, ← hoPullback.condition₁,
            Category.assoc, lift_fst]))
    (hoPullback.snd _ _) (hoPullback.path _ _ ≫ (ihom Δ[1]).map (snd _ _))
    (by rw [← Category.assoc, hoPullback.mk_fst, Category.assoc, pathSpace.map_ev,
          ← Category.assoc, ← hoPullback.condition₀, Category.assoc, lift_snd])
    (by rw [Category.assoc, pathSpace.map_ev, ← Category.assoc, ← hoPullback.condition₁,
          Category.assoc, lift_snd])
  hom_inv_id := by
    refine hoPullback.hom_ext (hoPullback.hom_ext ?_ SSet.stdSimplex.ext₀ ?_) SSet.stdSimplex.ext₀ ?_
    · simp
    · simp only [Category.assoc, hoPullback.mk_fst, hoPullback.mk_path, hoPullback.mk_path_assoc]
      exact (pair_fst _ _).trans (Category.id_comp _).symm
    · simpa using pair_snd _ _
  inv_hom_id := by
    refine hoPullback.hom_ext ?_ SSet.stdSimplex.ext₀ ?_
    · simp
    · rw [Category.assoc, hoPullback.mk_path, pathSpace.comp_pair, ← Category.assoc,
        hoPullback.mk_fst, hoPullback.mk_path, hoPullback.mk_path, pair_eta, Category.id_comp]

theorem fibreIso_hom_fst {A B Z : SSet.{u}} (s : A ⟶ Z) (t : A ⟶ B) (x : Δ[0] ⟶ Z)
    (y : Δ[0] ⟶ B) :
    (fibreIso s t x y).hom ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ hoPullback.fst _ _ := by
  rw [fibreIso, hoPullback.mk_fst]

/-- The points over `y` in the under-slice of `x` are the arrows from `x` to `y`. -/
theorem fibre_proj (X : SimplicialObject SSet.{u}) (x y : (X _⦋0⦌) _⦋0⦌) :
    ∃ e : hoFiber ((under.proj X x).app (op ⦋0⦌)) y ≅ mapSpace X x y,
      e.hom ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ hoPullback.fst _ _ := by
  have h : X.map (SimplexCategory.δ 0).op = X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op := by
    rw [SimplexCategory.δ_zero_eq_const]
  have key {t : X _⦋1⦌ ⟶ X _⦋0⦌} (ht : X.map (SimplexCategory.δ 0).op = t) :
      ∃ e : hoFiber ((under.proj X x).app (op ⦋0⦌)) y ≅
        hoPullback (lift (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) t)
          (lift (SSet.const x) (SSet.const y) : Δ[0] ⟶ X _⦋0⦌ ⊗ X _⦋0⦌),
        e.hom ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ hoPullback.fst _ _ := by
    subst ht
    exact ⟨fibreIso _ _ _ _, fibreIso_hom_fst _ _ _ _⟩
  exact key h

/-- The projection sends an arrow that starts at `x` to its end. -/
theorem proj_vertex (X : SimplicialObject SSet.{u}) (x : (X _⦋0⦌) _⦋0⦌)
    (p : ((under X x) _⦋0⦌) _⦋0⦌) :
    ((under.proj X x).app (op ⦋0⦌)).app (op ⦋0⦌) p =
      edgeTarget X (((hoPullbackFunctor.fst _ _ : under X x ⟶ _).app (op ⦋0⦌)).app (op ⦋0⦌) p) := by
  have h : X.map (SimplexCategory.δ 0).op = X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op := by
    rw [SimplexCategory.δ_zero_eq_const]
  exact congrArg (fun φ => φ.app (op ⦋0⦌)
    (((hoPullbackFunctor.fst _ _ : under X x ⟶ _).app (op ⦋0⦌)).app (op ⦋0⦌) p)) h

/-- The only arrow of a constant simplicial space on a set that starts at `s` is the identity. -/
theorem under_const (S : Type u) (s : S) : Subsingleton
    (((under ((SimplicialObject.const SSet.{u}).obj (HigherCat.discrete.obj S)) s) _⦋0⦌) _⦋0⦌) :=
  have : Subsingleton (discreteFibre (𝟙 (HigherCat.discrete.obj S)) (SSet.const s)) :=
    ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  (discreteFibre.vertexEquiv (hasConstantPaths_discrete S) (𝟙 _)
    (SSet.const s)).injective.subsingleton

end Arrows

/-! ### Functoriality -/

section Map

variable {X Y Z : SimplicialObject SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : (X _⦋0⦌) _⦋0⦌)

theorem map_fst : under.map f x ≫ hoPullbackFunctor.fst _ _ =
    hoPullbackFunctor.fst _ _ ≫ (Decalage.dec SSet.{u}).map f :=
  hoPullbackFunctor.map_fst _ _ _ _ _

theorem map_proj : under.map f x ≫ under.proj Y _ = under.proj X x ≫ f := by
  unfold under.proj
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (map_fst f x)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (hoPullbackFunctor.fst _ _ ≫ ·) ((Decalage.proj SSet.{u}).naturality f)

theorem map_id : under.map (𝟙 X) x = 𝟙 (under X x) := 
  NatTrans.ext <| funext fun n => hoPullback.map_id (((Decalage.vertex SSet.{u}).app X).app n) _

theorem map_comp : under.map (f ≫ g) x = under.map f x ≫ under.map g _ := 
  ((hoPullbackFunctor.map_comp ((Decalage.dec SSet.{u}).map f) (𝟙 _)
     ((SimplicialObject.const SSet.{u}).map (f.app (op ⦋0⦌))) _ _
     ((Decalage.dec SSet.{u}).map g) (𝟙 _)
     ((SimplicialObject.const SSet.{u}).map (g.app (op ⦋0⦌))) _ _).trans
   (hoPullbackFunctor.map_congr _ _ ((Decalage.dec _).map_comp f g).symm (Category.comp_id _) rfl)).symm

end Map

/-! ### The nerve of a category -/

section Nerve

variable {C : Type u} [Category.{u} C]

/-- A chain of arrows, as a chain of arrows under its first vertex. -/
def toUnder {c : C} {n : ℕ} (F : ComposableArrows C (n + 1)) (h : F.obj 0 = c) :
    ComposableArrows (Under c) n where
  obj i := Under.mk (eqToHom h.symm ≫ F.map (homOfLE (Fin.zero_le i.succ)))
  map {i j} f := Under.homMk (F.map (homOfLE (Fin.succ_le_succ_iff.2 (leOfHom f)))) (by
    subst h
    dsimp
    rw [Category.id_comp, Category.id_comp, ← F.map_comp]
    rfl)
  map_id i := by
    ext
    exact F.map_id _
  map_comp f g := by
    ext
    exact F.map_comp _ _

/-- A chain of arrows under `c`, as a chain of arrows that starts at `c`. -/
def fromUnder {c : C} {n : ℕ} (G : ComposableArrows (Under c) n) : ComposableArrows C (n + 1) :=
  ComposableArrows.precomp (G ⋙ Under.forget c) (G.obj 0).hom

theorem fromUnder_toUnder {c : C} {n : ℕ} (F : ComposableArrows C (n + 1)) (h : F.obj 0 = c) :
    fromUnder (toUnder F h) = F := by
  subst h
  exact ComposableArrows.ext_succ rfl rfl
    ((Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm)

theorem fromUnder_map {c : C} {n : ℕ} (G : ComposableArrows (Under c) n) (i : Fin (n + 1)) :
    (fromUnder G).map (homOfLE (Fin.zero_le i.succ)) = (G.obj i).hom := by
  obtain ⟨i, hi⟩ := i
  cases i with
  | zero => rfl
  | succ i => exact Under.w (G.map (homOfLE (Fin.zero_le _)))

theorem right_conj {c : C} {X X' Y Y' : Under c} (h : X = X') (g : X' ⟶ Y') (h' : Y' = Y) :
    (eqToHom h ≫ g ≫ eqToHom h').right =
      eqToHom (congrArg (fun Z => Z.right) h) ≫ g.right ≫
        eqToHom (congrArg (fun Z => Z.right) h') := by
  subst h h'
  simp

theorem toUnder_fromUnder {c : C} {n : ℕ} (G : ComposableArrows (Under c) n) :
    toUnder (fromUnder G) rfl = G :=
  CategoryTheory.Functor.ext
    (fun i => congrArg Under.mk ((Category.id_comp _).trans (fromUnder_map G i)))
    fun _ _ f => Under.UnderMorphism.ext
      ((right_conj _ (G.map f) _).trans ((Category.id_comp _).trans (Category.comp_id _))).symm

theorem toUnder_congr {c : C} {n : ℕ} {F F' : ComposableArrows C (n + 1)} (e : F = F')
    (h : F.obj 0 = c) (h' : F'.obj 0 = c) : toUnder F h = toUnder F' h' := by
  subst e
  rfl

theorem toUnder_map {c : C} {m n : SimplexCategory} (f : m ⟶ n)
    (F : ComposableArrows C (n.len + 1)) (h : F.obj 0 = c) :
    toUnder ((nerve C).map (Decalage.shift.map f).op F) h =
      (nerve (Under c)).map f.op (toUnder F h) := by
  subst h
  rfl

variable (C) in
/-- The nerve of a category, as a simplicial space with discrete levels. -/
abbrev nerveSpace : SimplicialObject SSet.{u} :=
  nerve C ⋙ HigherCat.discrete

variable (c : ((nerveSpace C) _⦋0⦌) _⦋0⦌)

/-- The object of `C` given by a point `c` of the space of objects of the nerve. -/
abbrev pt : C :=
  ComposableArrows.obj' (n := 0) c 0

/-- The chains of arrows of `C` that start at `c`. -/
abbrev Chain (n : ℕ) : Type u :=
  discreteFibre (((Decalage.vertex SSet.{u}).app (nerveSpace C)).app (op ⦋n⦌))
    (SSet.const c : Δ[0] ⟶ (nerveSpace C) _⦋0⦌)

variable {c} in
theorem Chain.obj_zero {n : ℕ} (F : Chain c n) : F.1.obj 0 = pt c :=
  congrArg (fun K : ComposableArrows C 0 => K.obj 0) F.2

/-- The chains of arrows of `C` that start at `c` are the chains of arrows under `c`. -/
def chainEquiv (n : ℕ) : Chain c n ≃ ComposableArrows (Under (pt c)) n where
  toFun F := toUnder F.1 F.obj_zero
  invFun G := ⟨fromUnder G, ComposableArrows.ext₀ rfl⟩
  left_inv _ := Subtype.ext (fromUnder_toUnder _ _)
  right_inv G := toUnder_fromUnder G

/-- The chain of arrows given by a point of the under-slice. -/
noncomputable abbrev chain {n : SimplexCategoryᵒᵖ} (p : ((under (nerveSpace C) c).obj n) _⦋0⦌) :
    Chain c n.unop.len :=
  (discreteFibre.proj _ _ (hasConstantPaths_discrete _)).app (op ⦋0⦌) p

theorem chain_val {n : SimplexCategoryᵒᵖ} (p : ((under (nerveSpace C) c).obj n) _⦋0⦌) :
    (chain c p).val = (hoPullback.fst _ _).app (op ⦋0⦌) p :=
  discreteFibre.proj_app_val _ _ (hasConstantPaths_discrete _) _

theorem chain_map {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n)
    (p : ((under (nerveSpace C) c).obj m) _⦋0⦌) :
    (chain c (((under (nerveSpace C) c).map f).app (op ⦋0⦌) p)).val =
      (nerve C).map (Decalage.shift.map f.unop).op (chain c p).val :=
  (chain_val c _).trans <|
    (hoPullback.map_fst_app _ _ _
      (((Decalage.vertex SSet.{u}).app (nerveSpace C)).naturality f).symm
      (((SimplicialObject.const SSet.{u}).map
        (SSet.const c : Δ[0] ⟶ (nerveSpace C) _⦋0⦌)).naturality f).symm _ _).trans <|
      congrArg ((nerve C).map (Decalage.shift.map f.unop).op) (chain_val c _).symm

/-- The under-slice of the nerve of a category is the nerve of the category of arrows under `c`. -/
noncomputable def nerveUnderIso : under (nerveSpace C) c ≅ nerveSpace (Under (pt c)) :=
  NatIso.ofComponents (fun n => discreteFibreIso (hasConstantPaths_discrete _) _ _ ≪≫
    HigherCat.discrete.mapIso (Equiv.toIso (chainEquiv c n.unop.len))) fun f =>
    discrete_hom_ext fun p => (toUnder_congr (chain_map c f p) (Chain.obj_zero _)
      (Chain.obj_zero _)).trans (toUnder_map f.unop _ (Chain.obj_zero _))

/-- The projection of the under-slice is the functor that forgets the arrow from `c`. -/
theorem nerveUnderIso_forget :
    (nerveUnderIso c).hom ≫ Functor.whiskerRight (nerveMap (Under.forget (pt c))) _ =
      under.proj (nerveSpace C) c :=
  NatTrans.ext <| funext fun _ => discrete_hom_ext fun p =>
    congrArg ((nerve C).map (SimplexCategory.δ 0).op) (chain_val c p)

theorem toUnder_post {D : Type u} [Category.{u} D] (Φ : C ⥤ D) {d : C} {n : ℕ}
    (F : ComposableArrows C (n + 1)) (h : F.obj 0 = d) :
    toUnder (F ⋙ Φ) (congrArg Φ.obj h) = toUnder F h ⋙ Under.post Φ := by
  subst h
  refine CategoryTheory.Functor.ext (fun i => congrArg Under.mk ?_) fun _ _ f =>
    Under.UnderMorphism.ext ?_
  · exact (Category.id_comp _).trans (congrArg Φ.map (Category.id_comp _).symm)
  · exact ((right_conj _ _ _).trans ((Category.id_comp _).trans (Category.comp_id _))).symm

theorem chain_post {D : Type u} [Category.{u} D] (Φ : C ⥤ D) {n : SimplexCategoryᵒᵖ}
    (p : ((under (nerveSpace C) c).obj n) _⦋0⦌) :
    (chain _ (((under.map (Functor.whiskerRight (nerveMap Φ) HigherCat.discrete) c).app n).app
      (op ⦋0⦌) p)).val = (chain c p).val ⋙ Φ :=
  (chain_val _ _).trans <|
    (congrArg (fun φ => (φ.app n).app (op ⦋0⦌) p)
      (map_fst (Functor.whiskerRight (nerveMap Φ) HigherCat.discrete) c)).trans <|
      congrArg (· ⋙ Φ) (chain_val c p).symm

/-- The map of under-slices induced by a functor is induced by the functor on the arrows under
`c`. -/
theorem nerveUnderIso_post {D : Type u} [Category.{u} D] (Φ : C ⥤ D) :
    under.map (Functor.whiskerRight (nerveMap Φ) HigherCat.discrete) c ≫ (nerveUnderIso _).hom =
      (nerveUnderIso c).hom ≫ Functor.whiskerRight (nerveMap (Under.post Φ)) _ :=
  NatTrans.ext <| funext fun _ => discrete_hom_ext fun p =>
    (toUnder_congr (chain_post c Φ p) (Chain.obj_zero _)
      (congrArg Φ.obj (Chain.obj_zero (chain c p)))).trans
      (toUnder_post Φ (chain c p).1 (Chain.obj_zero (chain c p)))

end Nerve

end Published2.SegalSpaceUnderSanity
