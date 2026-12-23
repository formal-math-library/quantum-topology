import Canon.AlgebraicTopology.Quasicategory.Monad.Module
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.Quasicategory.Monad.Module

open SSet

variable {C : Type (u + 1)} [Category.{u} C] (A : C)

/-- Padding a morphism with identities. -/
theorem comp_id_eq_id_comp_comp_id {X Y : C} (f : X ⟶ Y) : f ≫ 𝟙 Y = 𝟙 X ≫ f ≫ 𝟙 Y := by
  simp only [Category.comp_id, Category.id_comp]

/-- Padding a morphism with identities. -/
theorem id_comp_eq_id_comp_comp_id {X Y : C} (f : X ⟶ Y) : 𝟙 X ≫ f = 𝟙 X ≫ f ≫ 𝟙 Y := by
  simp only [Category.comp_id]

/-- Each `B ∈ C_{/A}` gives its augmentation arrow `B.hom : B → A`. -/
def augmentationArrows : Over A ⥤ ComposableArrows C 1 where
  obj B := ComposableArrows.mk₁ B.hom
  map {X Y} f := ComposableArrows.homMk₁ f.left (𝟙 A)
    (show X.hom ≫ 𝟙 A = f.left ≫ Y.hom from (Category.comp_id _).trans (Over.w f).symm)
  map_id _ := ComposableArrows.hom_ext₁ rfl rfl
  map_comp _ _ := ComposableArrows.hom_ext₁ rfl (Category.id_comp _).symm

/-- The functor `C_{/A} × [1] ⥤ C`, `(B, 0) ↦ B`, `(B, 1) ↦ A`, `(B, 0 ≤ 1) ↦ B.hom`. -/
def augmentationFunctor : Over A × Fin 2 ⥤ C :=
  Functor.uncurry.obj (augmentationArrows A)

/-- The nerve of `augmentationFunctor`, a map `N(C_{/A}) × Δ¹ ⟶ N(C)`. -/
def augmentationHom : nerve (Over A) ⊗ Δ[1] ⟶ nerve C where
  app _ := ↾fun x =>
    x.1.prod' (stdSimplex.objEquiv x.2).toOrderHom.monotone.functor ⋙ augmentationFunctor A
  naturality _ _ _ := rfl

/-- The augmentation of the slice `C_{/A}`: the augmentation of the nerve of the forgetful
functor `Over.forget A` to the constant functor at `A`, whose component at `B` is
`B.hom : B → A`. -/
def augmentationOver :
    Augmentation (nerveMap (Over.forget A)) (ComposableArrows.mk₀ A) where
  hom := augmentationHom A
  hom_zero := by
    ext m x
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j f => ?_)
    exact comp_id_eq_id_comp_comp_id _
  hom_one := by
    ext m x
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j f => ?_)
    exact comp_id_eq_id_comp_comp_id _

/-- The augmentation `B → ℤ` of commutative rings over `ℤ`: the discrete shadow of the
augmentation of `CAlg_{/A}` (Lurie, Higher Algebra, §7.3.4) at `A = ℤ`, on the nerve of the slice
`CRing_{/ℤ}`, from the forgetful functor to `CRing` to the constant functor at `ℤ`. -/
def commRingAugmentation :
    Augmentation (nerveMap (Over.forget (CommRingCat.of ℤ)))
      (ComposableArrows.mk₀ (CommRingCat.of ℤ)) :=
  augmentationOver (CommRingCat.of ℤ)

/-- Non-degeneracy: the edge of `augmentationOver` at `B` is the augmentation `B.hom` itself
(here `ℤ[x] → ℤ`, `x ↦ 0`, for instance, is not an identity). -/
theorem augmentationOver_edge (B : Over A) :
    (augmentationOver A).hom.app (Opposite.op ⦋1⦌)
        (show (nerve (Over A) ⊗ Δ[1]) _⦋1⦌ from
          (ComposableArrows.mk₁ (𝟙 B), stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
      ComposableArrows.mk₁ B.hom := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact id_comp_eq_id_comp_comp_id B.hom

section Elements
variable {D : Type} [Category.{0} D] {F : D ⥤ Type}

theorem eqToHom_val' {e e' : F.Elements} (h : e = e') :
    (eqToHom h).1 = eqToHom (congrArg Sigma.fst h) := by
  subst h; rfl

theorem elem_eq {e₀ e e' : F.Elements} (f : e₀ ⟶ e) (g : e₀ ⟶ e') (h : e.1 = e'.1)
    (hfg : f.1 ≫ eqToHom h = g.1) : e = e' := by
  obtain ⟨c, x⟩ := e
  obtain ⟨c', x'⟩ := e'
  obtain rfl : c = c' := h
  simp only [eqToHom_refl, Category.comp_id] at hfg
  have h1 := f.2
  have h2 := g.2
  rw [hfg] at h1
  exact Functor.Elements.ext _ _ rfl (by simpa using h1.symm.trans h2)

theorem eqToHom_sandwich {a b c d : D} (x : b ⟶ c) (p : a = b) (q : c = d) (r : d = c)
    (p' : a = b) : (eqToHom p ≫ x ≫ eqToHom q) ≫ eqToHom r = eqToHom p' ≫ x := by
  subst p q; simp

/-- Simplices of `N(∫F)` are determined by their image in `N(D)` and their first vertex. -/
theorem simplex_eq {k : ℕ} (L L' : ComposableArrows F.Elements k)
    (hπ : L ⋙ CategoryOfElements.π F = L' ⋙ CategoryOfElements.π F)
    (h0 : L.obj 0 = L'.obj 0) : L = L' := by
  have hobj : ∀ i, L.obj i = L'.obj i := fun i =>
    elem_eq (L.map (homOfLE (Fin.zero_le i))) (eqToHom h0 ≫ L'.map (homOfLE (Fin.zero_le i)))
      (Functor.congr_obj hπ i) (by
        have := Functor.congr_hom hπ (homOfLE (Fin.zero_le i))
        simp only [Functor.comp_map] at this
        change (L.map _).1 = _ at this
        rw [this, CategoryOfElements.comp_val, eqToHom_val']
        exact eqToHom_sandwich _ _ _ _ _)
  refine CategoryTheory.Functor.ext hobj fun i j φ => (CategoryOfElements.π F).map_injective ?_
  have := Functor.congr_hom hπ φ
  simp only [Functor.comp_map] at this
  rw [this, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]

/-- The lift of a simplex of `N(D)` to `N(∫F)` with prescribed first vertex. -/
def liftSimplex {k : ℕ} (G : ComposableArrows D k) (e₀ : F.Elements) (h : e₀.1 = G.obj 0) :
    ComposableArrows F.Elements k where
  obj i := ⟨G.obj i, F.map (eqToHom h ≫ G.map (homOfLE (Fin.zero_le i))) e₀.2⟩
  map {i j} φ := ⟨G.map φ, by
    rw [← Functor.map_comp_apply, Category.assoc, ← G.map_comp]; rfl⟩
  map_id i := CategoryOfElements.ext _ _ _ (G.map_id i)
  map_comp φ ψ := CategoryOfElements.ext _ _ _ (G.map_comp φ ψ)

theorem liftSimplex_π {k : ℕ} (G : ComposableArrows D k) (e₀ : F.Elements)
    (h : e₀.1 = G.obj 0) : liftSimplex G e₀ h ⋙ CategoryOfElements.π F = G :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by
    exact (Category.comp_id _).symm.trans (Category.id_comp _).symm)

theorem liftSimplex_obj_zero {k : ℕ} (G : ComposableArrows D k) (e₀ : F.Elements)
    (h : e₀.1 = G.obj 0) : (liftSimplex G e₀ h).obj 0 = e₀ := by
  obtain ⟨c, x⟩ := e₀
  change (⟨G.obj 0, F.map (eqToHom h ≫ G.map (homOfLE (Fin.zero_le 0))) x⟩ : F.Elements) = _
  rw [show (homOfLE (Fin.zero_le (0 : Fin (k + 1)))) = 𝟙 _ from rfl, G.map_id,
    Category.comp_id]
  simp only at h
  generalize G.obj 0 = d at h ⊢
  subst h
  simp

/-- The vertex `0` of the horn `Λ[n+2, 0]`. -/
def hornVertexZero (n : ℕ) : (Λ[n + 2, 0] : SSet.{0}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm 0, by
    rw [mem_horn_iff_notMem_range]
    exact ⟨1, by simp, by
      rintro ⟨i, hi⟩
      change (0 : Fin (n + 3)) = 1 at hi
      simp at hi⟩⟩

/-- Prepending the vertex `0` to a simplex of `Λ[n+2, 0]`. -/
def hornCone {n d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) :
    (Λ[n + 2, 0] : SSet.{0}) _⦋d + 1⦌ :=
  ⟨stdSimplex.objMk ⟨Fin.cons 0 fun i => t.1 i, by
      intro a b hab
      induction a using Fin.cases with
      | zero => exact Fin.zero_le _
      | succ a =>
        induction b using Fin.cases with
        | zero => exact absurd hab (by simp)
        | succ b => simpa using stdSimplex.monotone_apply t.1 (Fin.succ_le_succ_iff.1 hab)⟩, by
    obtain ⟨j, hj, hr⟩ := (mem_horn_iff_notMem_range _ _).1 t.2
    rw [mem_horn_iff_notMem_range]
    refine ⟨j, hj, ?_⟩
    rintro ⟨i, hi⟩
    induction i using Fin.cases with
    | zero =>
      have hi' : (Fin.cons (0 : Fin (n + 3)) (fun i => t.1 i) : Fin (d + 2) → Fin (n + 3)) 0 = j :=
        hi
      exact hj (by simpa using hi'.symm)
    | succ i =>
      have hi' : (Fin.cons (0 : Fin (n + 3)) (fun i => t.1 i) : Fin (d + 2) → Fin (n + 3))
        i.succ = j := hi
      exact hr ⟨i, by simpa using hi'⟩⟩

variable (F) in
/-- The map `N(∫F) ⟶ N(D)` (ulifted). -/
abbrev elemProj : uliftFunctor.{0}.obj (nerve F.Elements) ⟶ uliftFunctor.{0}.obj (nerve D) :=
  uliftFunctor.map (nerveMap (CategoryOfElements.π F))

/-- Every edge of `N(∫F) ⟶ N(D)` is coCartesian (it is a left fibration). -/
theorem isCocartesianEdge_elemProj (e : (uliftFunctor.{0}.obj (nerve F.Elements)) _⦋1⦌) :
    IsCocartesianEdge (elemProj F) e := by
  intro n σ τ _ sq
  obtain ⟨g, rfl⟩ := SSet.yonedaEquiv.symm.surjective τ
  let e₀ := (σ.app _ (hornVertexZero n)).down.obj 0
  have h : e₀.1 = g.down.obj 0 :=
    congrArg (fun φ => ((φ.app _ (hornVertexZero n)).down.obj 0 : D)) sq.w
  let s : (uliftFunctor.{0}.obj (nerve F.Elements)) _⦋n + 2⦌ :=
    ULift.up (liftSimplex g.down e₀ h)
  have hs : SSet.yonedaEquiv.symm s ≫ elemProj F = SSet.yonedaEquiv.symm g := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ULift.ext _ _ (liftSimplex_π _ _ _)
  refine ⟨⟨⟨SSet.yonedaEquiv.symm s, ?_, hs⟩⟩⟩
  ext m t
  induction m using Opposite.rec with | op m => ?_
  obtain ⟨d⟩ := m
  have ht : t = (Λ[n + 2, 0] : SSet.{0}).map (SimplexCategory.δ 0).op (hornCone t) :=
    Subtype.ext (DFunLike.ext _ _ fun i => by
      change _ = (Fin.cons (0 : Fin (n + 3)) (fun i => t.1 i) : Fin (d + 2) → Fin (n + 3))
        ((SimplexCategory.δ (0 : Fin (d + 2))).toOrderHom i)
      simp [SimplexCategory.δ])
  have hp : Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm s ≫ elemProj F = σ ≫ elemProj F := by
    rw [hs, sq.w]
  have key : (Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm s).app _ (hornCone t) =
      σ.app _ (hornCone t) := by
    apply ULift.ext
    apply simplex_eq
    · exact congrArg (fun φ => (φ.app _ (hornCone t)).down) hp
    · have hv : (Λ[n + 2, 0] : SSet.{0}).map (⦋0⦌.const ⦋d + 1⦌ 0).op (hornCone t) =
          hornVertexZero n := Subtype.ext (DFunLike.ext _ _ fun i => by
            fin_cases i; rfl)
      have h1 := congrArg (fun x => x.down.obj 0) (σ.naturality_apply
        (⦋0⦌.const ⦋d + 1⦌ 0).op (hornCone t))
      simp only [hv] at h1
      refine Eq.trans ?_ h1
      exact liftSimplex_obj_zero _ _ _
  have n1 := NatTrans.naturality_apply (Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm s)
    (SimplexCategory.δ (0 : Fin (d + 2))).op (hornCone t)
  have n2 := NatTrans.naturality_apply σ (SimplexCategory.δ (0 : Fin (d + 2))).op (hornCone t)
  show (Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm s).app _ t = σ.app _ t
  rw [ht, n1, n2, key]

end Elements

/-- Pushing a tuple along a map of `LM^⊗`, summing over each (ordered) fibre. -/
def lmPush {x y : LM} (g : x ⟶ y) (v : Fin x.n → ℕ) (j : Fin y.n) : ℕ :=
  ((g.toAss.fibre j).map v).sum

theorem lmPush_id (x : LM) (v : Fin x.n → ℕ) : lmPush (𝟙 x) v = v := by
  funext j
  change ([j].map v).sum = v j
  simp

theorem sum_map_flatMap {m n : ℕ} (f : Fin n → List (Fin m)) (v : Fin m → ℕ)
    (l : List (Fin n)) : ((l.flatMap f).map v).sum = (l.map fun j => ((f j).map v).sum).sum := by
  induction l with
  | nil => rfl
  | cons j l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

theorem lmPush_comp {x y z : LM} (f : x ⟶ y) (g : y ⟶ z) (v : Fin x.n → ℕ) :
    lmPush (f ≫ g) v = lmPush g (lmPush f v) := by
  funext k
  change (((g.toAss.fibre k).flatMap f.toAss.fibre).map v).sum = _
  rw [sum_map_flatMap]
  rfl

/-- The monoid `(ℕ, +)` acting on the set `ℕ` by addition, as a functor `LM^⊗ ⥤ Set`:
`(⟨n⟩, S) ↦ ℕⁿ`, a map acting by summing over fibres (the discrete left-tensoring of HA
Example 4.2.1.20 for `M = ℕ` acting on itself). -/
def natLM : LM ⥤ Type where
  obj x := Fin x.n → ℕ
  map g := TypeCat.ofHom (lmPush g)
  map_id x := by ext v; exact congrFun (lmPush_id x v) _
  map_comp f g := by ext v; exact congrFun (lmPush_comp f g v) _

/-- `C^⊗ = N(∫ natLM)`. -/
abbrev natLMTotal : SSet.{0} := uliftFunctor.{0}.obj (nerve natLM.Elements)

/-- `q : C^⊗ ⟶ N(LM^⊗)`, a discrete opfibration. -/
abbrev natLMProj : natLMTotal ⟶ lmNerve.{0} := elemProj natLM

/-- The constant `k`-simplex at an object. -/
def constSimplex (e : natLM.Elements) (k : SimplexCategoryᵒᵖ) : natLMTotal.obj k :=
  ULift.up ((Functor.const _).obj e)

/-- The entries of an object lying over `x`. -/
def valOf {x : LM} (e : natLM.Elements) (h : e.1 = x) : Fin x.n → ℕ :=
  fun j => e.2 (Fin.cast (congrArg LM.n h).symm j)

theorem eq_valOf {x : LM} (e : natLM.Elements) (h : e.1 = x) : e = ⟨x, valOf e h⟩ := by
  obtain ⟨X, a⟩ := e
  change X = x at h
  subst h
  rfl

theorem fiber_obj_zero {x : LM} (k : SimplexCategoryᵒᵖ)
    (u : (fiber natLMProj (lmVertex x)).obj k) :
    (((pullback.fst _ _ : fiber natLMProj (lmVertex x) ⟶ _).app k u).down.obj 0).1 = x :=
  Functor.congr_obj (congrArg (fun φ => (φ.app k u).down) (pullback.condition (f := natLMProj)
    (g := const (X := Δ[0]) (lmVertex x)))) 0

/-- The entries of a simplex of the fibre `C^⊗_x` (it is constant). -/
def fiberValFun {x : LM} (k : SimplexCategoryᵒᵖ) (u : (fiber natLMProj (lmVertex x)).obj k) :
    Fin x.n → ℕ :=
  valOf _ (fiber_obj_zero k u)

theorem fiber_fst {x : LM} (k : SimplexCategoryᵒᵖ) (u : (fiber natLMProj (lmVertex x)).obj k) :
    (pullback.fst _ _ : fiber natLMProj (lmVertex x) ⟶ _).app k u =
      constSimplex ⟨x, fiberValFun k u⟩ k := by
  have hc := congrArg (fun φ => (φ.app k u).down) (pullback.condition (f := natLMProj)
    (g := const (X := Δ[0]) (lmVertex x)))
  apply ULift.ext
  apply simplex_eq
  · exact hc
  · exact eq_valOf _ _

theorem fiberValFun_naturality {x : LM} {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (u : (fiber natLMProj (lmVertex x)).obj k) :
    fiberValFun k' ((fiber natLMProj (lmVertex x)).map θ u) = fiberValFun k u := by
  have h1 := fiber_fst k' ((fiber natLMProj (lmVertex x)).map θ u)
  rw [NatTrans.naturality_apply, fiber_fst k u] at h1
  have h2 : (⟨x, fiberValFun k u⟩ : natLM.Elements) =
      ⟨x, fiberValFun k' ((fiber natLMProj (lmVertex x)).map θ u)⟩ :=
    congrArg (fun y : natLMTotal.obj k' => y.down.obj 0) h1
  exact (eq_of_heq (Sigma.mk.inj h2).2).symm

/-- The point of `(⟨1⟩, S)`. -/
abbrev pt₀ (c : LM.Color) : Fin (LM.ofColor c).n := ⟨0, Nat.zero_lt_one⟩

/-- `C_a × C_m`. -/
abbrev natPairs : SSet.{0} := lmAlgebraFiber natLMProj ⊗ lmModuleFiber natLMProj

/-- The constant simplicial set on `ℕ × ℕ`. -/
abbrev natPairConst : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj (ℕ × ℕ)

/-- `C_a × C_m` is the discrete simplicial set on `ℕ × ℕ`: `(c, M) ↦ (c, M)`. -/
def pairVal : natPairs ⟶ natPairConst where
  app k := TypeCat.ofHom fun p =>
    (fiberValFun k ((fst _ _ : natPairs ⟶ _).app k p) (pt₀ .a),
      fiberValFun k ((snd _ _ : natPairs ⟶ _).app k p) (pt₀ .m))
  naturality k k' θ := by
    ext p
    change (fiberValFun k' ((fst _ _ : natPairs ⟶ _).app k' (natPairs.map θ p)) (pt₀ .a),
      fiberValFun k' ((snd _ _ : natPairs ⟶ _).app k' (natPairs.map θ p)) (pt₀ .m)) = _
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, fiberValFun_naturality,
      fiberValFun_naturality]
    rfl

/-- The map from a constant simplicial set to `C^⊗` taking `s` to the constant simplex at
`g s`. -/
def constMap {S : Type} (g : S → natLM.Elements) :
    (Functor.const SimplexCategoryᵒᵖ).obj S ⟶ natLMTotal where
  app k := TypeCat.ofHom fun s => constSimplex (g s) k
  naturality _ _ _ := rfl

/-- The object `(c, M) ∈ C^⊗_{(a, m)}`. -/
def pairObj (p : ℕ × ℕ) : natLM.Elements := ⟨LM.tuple 1, ![p.1, p.2]⟩

/-- The object `c + M ∈ C_m`. -/
def actObj (p : ℕ × ℕ) : natLM.Elements := ⟨LM.ofColor .m, fun _ => p.1 + p.2⟩

theorem proj_constMap {S : Type} (x : LM) (g : S → Fin x.n → ℕ) :
    constMap (fun s => ⟨x, g s⟩) ≫ natLMProj = const (lmVertex x) := by
  ext k s
  apply ULift.ext
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => ?_)
  simp
  rfl

/-- The edge of `C^⊗` named by a morphism of `∫ natLM`. -/
abbrev edgeOf {x y : natLM.Elements} (f : x ⟶ y) : natLMTotal _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ f)

theorem edgeOf_proj {x y : natLM.Elements} (f : x ⟶ y) :
    natLMProj.app _ (edgeOf f) = lmEdge f.1 :=
  ULift.ext _ _ (nerveMap_app_mk₁ (CategoryOfElements.π natLM) f)

theorem edgeOf_app_const {x y : natLM.Elements} (f : x ⟶ y) {A : SSet.{0}}
    (k : SimplexCategoryᵒᵖ) (a : A.obj k) (v : Fin 2) :
    (SSet.yonedaEquiv.symm (edgeOf f)).app k
      ((const (X := A) (stdSimplex.obj₀Equiv.symm v) : A ⟶ Δ[1]).app k a) =
        constSimplex ((ComposableArrows.mk₁ f).obj v) k := by
  apply ULift.ext
  refine CategoryTheory.Functor.ext (fun i => rfl) (fun i j φ => ?_)
  simp only [constSimplex, Functor.const_obj_map]
  exact (ComposableArrows.mk₁ f).map_id v

/-- The morphism `(c, M) ⟶ g_!(c, M)` of `∫ natLM` over `g : (a, m) ⟶ y`. -/
def pushHom {y : LM} (g : LM.tuple 1 ⟶ y) (p : ℕ × ℕ) :
    pairObj p ⟶ ⟨y, lmPush g ![p.1, p.2]⟩ :=
  ⟨g, rfl⟩

/-- The homotopy `(ℕ × ℕ) × Δ¹ ⟶ C^⊗` whose edge at `(c, M)` is `(c, M) ⟶ g_!(c, M)`. -/
def transHom {y : LM} (g : LM.tuple 1 ⟶ y) : natPairConst ⊗ Δ[1] ⟶ natLMTotal where
  app k := TypeCat.ofHom fun x =>
    (SSet.yonedaEquiv.symm (edgeOf (pushHom g ((fst natPairConst Δ[1]).app k x)))).app k
      ((snd natPairConst Δ[1]).app k x)
  naturality k k' θ := by
    ext x
    have h1 := NatTrans.naturality_apply (fst natPairConst Δ[1]) θ x
    have h3 := NatTrans.naturality_apply (snd natPairConst Δ[1]) θ x
    change (SSet.yonedaEquiv.symm (edgeOf _)).app k' _ = natLMTotal.map θ _
    erw [h1, h3]
    exact NatTrans.naturality_apply _ θ _

/-- The coCartesian transport `C_a × C_m × Δ¹ ⟶ C^⊗` along `g`: `(c, M) ↦ ((c, M) ⟶ g_!(c, M))`. -/
def transport {y : LM} (g : LM.tuple 1 ⟶ y) : natPairs ⊗ Δ[1] ⟶ natLMTotal :=
  lift (fst _ _ ≫ pairVal) (snd _ _) ≫ transHom g

theorem transport_over {y : LM} (g : LM.tuple 1 ⟶ y) :
    transport g ≫ natLMProj = snd _ _ ≫ SSet.yonedaEquiv.symm (lmEdge g) := by
  have h (p : ℕ × ℕ) : SSet.yonedaEquiv.symm (edgeOf (pushHom g p)) ≫ natLMProj =
      SSet.yonedaEquiv.symm (lmEdge g) := by
    rw [yonedaEquiv_symm_comp]
    exact congrArg _ (edgeOf_proj _)
  ext k x
  exact congrArg (fun f => f.app k ((snd _ Δ[1]).app k x)) (h _)

theorem transport_zero {y : LM} (g : LM.tuple 1 ⟶ y) :
    lift (𝟙 natPairs) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ transport g =
      pairVal ≫ constMap pairObj := by
  ext k u
  exact edgeOf_app_const (A := natPairs) (pushHom g (pairVal.app k u)) k u 0

theorem transport_one {y : LM} (g : LM.tuple 1 ⟶ y) :
    lift (𝟙 natPairs) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ transport g =
      pairVal ≫ constMap (fun p : ℕ × ℕ => ⟨y, lmPush g ![p.1, p.2]⟩) := by
  ext k u
  exact edgeOf_app_const (A := natPairs) (pushHom g (pairVal.app k u)) k u 1

theorem isCocartesianTransportOver {y : LM} (g : LM.tuple 1 ⟶ y) {F₁ : natPairs ⟶ natLMTotal}
    (h : pairVal ≫ constMap (fun p : ℕ × ℕ => ⟨y, lmPush g ![p.1, p.2]⟩) = F₁) :
    IsCocartesianTransportOver natLMProj (lmEdge g) (pairVal ≫ constMap pairObj) F₁
      (transport g) :=
  ⟨transport_zero g, (transport_one g).trans h, transport_over g,
    fun _ => isCocartesianEdge_elemProj _⟩

theorem fiber_eq_constMap (c : LM.Color) {A : SSet.{0}}
    (π : A ⟶ fiber natLMProj (lmVertex (LM.ofColor c))) (v : A ⟶ natPairConst)
    (w : ℕ × ℕ → ℕ) (hw : ∀ k a, w (v.app k a) = fiberValFun k (π.app k a) (pt₀ c)) :
    v ≫ constMap (fun p => ⟨LM.ofColor c, fun _ => w p⟩) = π ≫ pullback.fst _ _ := by
  ext k a
  refine Eq.trans ?_ (fiber_fst k (π.app k a)).symm
  change constSimplex _ k = constSimplex _ k
  congr 2
  refine congrArg (Sigma.mk _) (funext fun j => ?_)
  rw [Subsingleton.elim (α := Fin 1) j (pt₀ c)]
  exact hw k a

/-- The action `(c, M) ↦ c + M`, `C_a × C_m ⟶ C_m`. -/
def natAct : natPairs ⟶ lmModuleFiber natLMProj :=
  pullback.lift (pairVal ≫ constMap actObj) (stdSimplex.isTerminalObj₀.from _) (by
    rw [Category.assoc, show constMap actObj ≫ natLMProj = const (lmVertex (LM.ofColor .m)) from
      proj_constMap (S := ℕ × ℕ) (LM.ofColor .m) (fun p _ => p.1 + p.2), comp_const, comp_const])

/-- The monoid `(ℕ, +)` acting on itself, as a left-tensoring `C^⊗ = N(∫ natLM) ⟶ N(LM^⊗)`
(HA Remark 4.2.2.21): `pair (c, M) = (c, M)` over `(a, m)`, with coCartesian transports to `c`,
to `M` and to `c ⊗ M = c + M`. -/
def natLeftTensorAction : LeftTensorAction natLMProj where
  pair := pairVal ≫ constMap pairObj
  act := natAct
  transport_fst := ⟨_, isCocartesianTransportOver (LM.inertA 0)
    (fiber_eq_constMap .a (fst _ _) pairVal (fun p => p.1)
      (fun _ _ => rfl))⟩
  transport_snd := ⟨_, isCocartesianTransportOver LM.inertM
    (fiber_eq_constMap .m (snd _ _) pairVal (fun p => p.2)
      (fun _ _ => rfl))⟩
  transport_act := ⟨_, isCocartesianTransportOver (LM.act 1) (by
    rw [natAct, pullback.lift_fst]
    rfl)⟩

/-- Non-degeneracy: the action of `natLeftTensorAction` is `c ⊗ M = c + M` (so, e.g.,
`1 ⊗ - : C_m ⟶ C_m` is the successor map, not the identity). -/
theorem natLeftTensorAction_act :
    natLeftTensorAction.act ≫ pullback.fst _ _ = pairVal ≫ constMap actObj :=
  pullback.lift_fst _ _ _

end QT.Witnesses.AlgebraicTopology.Quasicategory.Monad.Module
