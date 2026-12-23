import Canon.AlgebraicTopology.Quasicategory.Operad.MoritaCategory
import Canon.AlgebraicTopology.Quasicategory.Operad.MoritaCategory.Sanity
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed Limits Simplicial Opposite
open SimplicialCategory SSet

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.Quasicategory.Operad.MoritaCategory

/-- The vertex number `j` of a `d`-simplex. -/
def vtx {S : SSet.{u}} {d : ℕ} (s : S _⦋d⦌) (j : Fin (d + 1)) :
    S _⦋0⦌ :=
  S.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ j).op s

theorem vtx_app {S W : SSet.{u}} (θ : S ⟶ W) {d : ℕ} (s : S _⦋d⦌)
    (j : Fin (d + 1)) : θ.app _ (vtx s j) = vtx (θ.app _ s) j := by
  unfold vtx
  exact NatTrans.naturality_apply θ _ s

theorem vtx_map {S : SSet.{u}} {c d : ℕ} (θ : ⦋c⦌ ⟶ ⦋d⦌) (s : S _⦋d⦌)
    (j : Fin (c + 1)) :
    vtx (S.map θ.op s) j = vtx s (θ.toOrderHom j) := by
  unfold vtx
  simp only [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]

theorem vtx_zero {S : SSet.{u}} (s : S _⦋0⦌) (j : Fin 1) :
    vtx s j = s := by
  obtain rfl : j = 0 := Subsingleton.elim j 0
  rw [vtx, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

/-- The degenerate edge on a vertex. -/
def degEdge {S : SSet.{u}} (s : S _⦋0⦌) : S _⦋1⦌ :=
  S.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op s

theorem vtx_degEdge {S : SSet.{u}} (s : S _⦋0⦌) (j : Fin 2) :
    vtx (degEdge s) j = s := by
  rw [degEdge, vtx_map]
  exact vtx_zero s _

theorem yonedaEquiv_symm_app_vtx {S : SSet.{u}} {d : ℕ} (s : S _⦋d⦌)
    (j : Fin (d + 1)) :
    (yonedaEquiv.symm s).app _ (stdSimplex.obj₀Equiv.symm j) = vtx s j :=
  rfl

/-- `W` is *separated* when a map into `W` is determined by its values on vertices. -/
def Sep (W : SSet.{u}) : Prop :=
  ∀ ⦃S : SSet.{u}⦄ (θ ψ : S ⟶ W), (∀ s : S _⦋0⦌, θ.app _ s = ψ.app _ s) → θ = ψ

theorem Sep.ext {W : SSet.{u}} (hW : Sep W) {d : ℕ} {w w' : W _⦋d⦌}
    (same : ∀ j, vtx w j = vtx w' j) : w = w' := by
  refine yonedaEquiv.symm.injective (hW (yonedaEquiv.symm w) (yonedaEquiv.symm w') fun s => ?_)
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
  exact same j

/-- Thinness of `W` with respect to a transitive relation `R` on its vertices: `W` is separated,
the endpoints of each edge are `R`-related, and a function on vertices that sends edges to
`R`-related pairs comes from a (necessarily unique) map into `W`. -/
structure Thin (W : SSet.{u}) where
  /-- The relation on vertices. -/
  R : W _⦋0⦌ → W _⦋0⦌ → Prop
  sep : Sep W
  rel (s : W _⦋1⦌) : R (vtx s 0) (vtx s 1)
  trans {p q r : W _⦋0⦌} (hpq : R p q) (hqr : R q r) : R p r
  /-- The map with prescribed values on vertices. -/
  lift {S : SSet.{u}} (ψ : S _⦋0⦌ → W _⦋0⦌)
    (hψ : ∀ s : S _⦋1⦌, R (ψ (vtx s 0)) (ψ (vtx s 1))) : S ⟶ W
  lift_app {S : SSet.{u}} (ψ : S _⦋0⦌ → W _⦋0⦌)
    (hψ : ∀ s : S _⦋1⦌, R (ψ (vtx s 0)) (ψ (vtx s 1))) (v : S _⦋0⦌) :
    (lift ψ hψ).app _ v = ψ v

theorem Thin.refl {W : SSet.{u}} (T : Thin W) (w : W _⦋0⦌) :
    T.R w w := by
  have loop := T.rel (degEdge w)
  rwa [vtx_degEdge, vtx_degEdge] at loop

theorem Thin.rel_app {S W : SSet.{u}} (T : Thin W) (θ : S ⟶ W)
    (s : S _⦋1⦌) : T.R (θ.app _ (vtx s 0)) (θ.app _ (vtx s 1)) := by
  have image := T.rel (θ.app _ s)
  rwa [← vtx_app, ← vtx_app] at image

theorem nerve_vtx {J : Type u} [Preorder J] {d : ℕ} (s : (nerve J) _⦋d⦌)
    (j : Fin (d + 1)) : nerveEquiv (vtx s j) = s.obj j :=
  rfl

theorem nerve_ext {J : Type u} [Preorder J] {d : ℕ} {s t : (nerve J) _⦋d⦌}
    (same : ∀ j, s.obj j = t.obj j) : s = t :=
  _root_.CategoryTheory.Functor.ext same fun _ _ _ => Subsingleton.elim _ _

/-- What a function on vertices, monotone along edges, does to `d`-simplices. -/
def nerveLiftApp {J : Type u} [Preorder J] {S : SSet.{u}} (ψ : S _⦋0⦌ → J)
    (hψ : ∀ s : S _⦋1⦌, ψ (vtx s 0) ≤ ψ (vtx s 1)) (d : ℕ) (t : S _⦋d⦌) :
    (nerve J) _⦋d⦌ :=
  Monotone.functor (f := fun a : Fin (d + 1) => ψ (vtx t a)) (fun a b hab => by
    have along := hψ (S.map (SimplexCategory.mkOfLe a b hab).op t)
    rw [vtx_map, vtx_map] at along
    exact along)

/-- The nerve of a preorder is thin. -/
def thinNerve (J : Type u) [Preorder J] :
    Thin (nerve J) where
  R a b := nerveEquiv a ≤ nerveEquiv b
  sep S θ ψ agree := by
    refine NatTrans.ext (funext fun c => ConcreteCategory.hom_ext _ _ fun s => ?_)
    refine nerve_ext fun j => ?_
    rw [← nerve_vtx, ← nerve_vtx,
      ← vtx_app, ← vtx_app, agree]
  rel s := leOfHom (s.map (homOfLE (Fin.zero_le 1)))
  trans := le_trans
  lift {S} ψ hψ :=
    { app c := ↾fun s => nerveLiftApp (fun v => nerveEquiv (ψ v)) hψ c.unop.len s
      naturality := by
        rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ θ
        refine ConcreteCategory.hom_ext _ _ fun s => ?_
        refine nerve_ext fun j => ?_
        change nerveEquiv (ψ (vtx (S.map θ.unop.op s) j)) = nerveEquiv (ψ (vtx s _))
        rw [vtx_map]
        rfl }
  lift_app ψ hψ s := by
    apply nerveEquiv.injective
    change nerveEquiv (ψ (vtx s 0)) = _
    rw [vtx_zero]

/-- The only vertex of `Δ[0]`. -/
abbrev pt : (Δ[0] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm 0

theorem eq_pt (s : (Δ[0] : SSet.{u}) _⦋0⦌) : s = pt := by
  refine stdSimplex.obj₀Equiv.injective ?_
  exact (Fin.fin_one_eq_zero _).trans (Fin.fin_one_eq_zero _).symm

theorem comp_app_apply {S W V : SSet.{u}} (θ : S ⟶ W) (ψ : W ⟶ V)
    {c : SimplexCategoryᵒᵖ} (s : S.obj c) :
    (θ ≫ ψ).app _ s = ψ.app _ (θ.app _ s) :=
  rfl

theorem const_app_zero {S W : SSet.{u}} (w : W _⦋0⦌) (s : S _⦋0⦌) :
    (const w : S ⟶ W).app _ s = w := by
  exact vtx_zero w 0

theorem yonedaEquiv_symm_app_zero {S : SSet.{u}} (s : S _⦋0⦌)
    (o : (Δ[0] : SSet.{u}) _⦋0⦌) : (yonedaEquiv.symm s).app _ o = s := by
  obtain rfl := eq_pt o
  exact (yonedaEquiv_symm_app_vtx s 0).trans (vtx_zero s 0)

theorem yonedaEquiv_symm_comp' {S W : SSet.{u}} {d : ℕ} (s : S _⦋d⦌)
    (θ : S ⟶ W) : yonedaEquiv.symm s ≫ θ = yonedaEquiv.symm (θ.app _ s) := by
  refine yonedaEquiv.injective ?_
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Thinness of the point `Δ[0]`. -/
def thinPoint :
    Thin (Δ[0] : SSet.{u}) where
  R _ _ := True
  sep _ _ _ _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  rel _ := trivial
  trans _ _ := trivial
  lift {S} _ _ := stdSimplex.isTerminalObj₀.from S
  lift_app ψ _ s := (eq_pt _).trans (eq_pt (ψ s)).symm

theorem pullback_cond_app {M N B : SSet.{u}} (p : M ⟶ B) (q : N ⟶ B)
    {c : SimplexCategoryᵒᵖ} (s : (pullback p q).obj c) :
    p.app _ ((pullback.fst p q).app _ s) = q.app _ ((pullback.snd p q).app _ s) := by
  have square := NatTrans.congr_app (pullback.condition (f := p) (g := q)) c
  exact ConcreteCategory.congr_hom square s

theorem pullback_ext' {M N B : SSet.{u}} {p : M ⟶ B} {q : N ⟶ B} {d : ℕ}
    {s t : (pullback p q) _⦋d⦌}
    (left : (pullback.fst p q).app _ s = (pullback.fst p q).app _ t)
    (right : (pullback.snd p q).app _ s = (pullback.snd p q).app _ t) : s = t := by
  refine yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
  · rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', left]
  · rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', right]

/-- The vertex of a pullback given by two vertices lying over the same one in the base. -/
def pullbackVertex {M N B : SSet.{u}} {p : M ⟶ B} {q : N ⟶ B}
    (m : M _⦋0⦌) (n : N _⦋0⦌) (over : p.app _ m = q.app _ n) :
    (pullback p q) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm m) (yonedaEquiv.symm n)
    (by rw [yonedaEquiv_symm_comp', over, yonedaEquiv_symm_comp']))

theorem pullbackVertex_fst {M N B : SSet.{u}} {p : M ⟶ B} {q : N ⟶ B}
    (m : M _⦋0⦌) (n : N _⦋0⦌) (over : p.app _ m = q.app _ n) :
    (pullback.fst p q).app _ (pullbackVertex m n over) = m := by
  unfold pullbackVertex
  rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

theorem pullbackVertex_snd {M N B : SSet.{u}} {p : M ⟶ B} {q : N ⟶ B}
    (m : M _⦋0⦌) (n : N _⦋0⦌) (over : p.app _ m = q.app _ n) :
    (pullback.snd p q).app _ (pullbackVertex m n over) = n := by
  unfold pullbackVertex
  rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- A pullback of thin simplicial sets over a separated base is thin. -/
def thinPullback {M N B : SSet.{u}} (p : M ⟶ B) (q : N ⟶ B)
    (U : Thin M) (V : Thin N) (hB : Sep B) :
    Thin (pullback p q) where
  R s t :=
    U.R ((pullback.fst p q).app _ s) ((pullback.fst p q).app _ t) ∧
      V.R ((pullback.snd p q).app _ s) ((pullback.snd p q).app _ t)
  sep S θ ψ agree := by
    refine pullback.hom_ext (U.sep _ _ fun s => ?_) (V.sep _ _ fun s => ?_) <;>
      simp only [comp_app_apply, agree]
  rel s := ⟨U.rel_app (pullback.fst p q) s, V.rel_app (pullback.snd p q) s⟩
  trans hst htr := ⟨U.trans hst.1 htr.1, V.trans hst.2 htr.2⟩
  lift ψ hψ := pullback.lift
    (U.lift (fun s => (pullback.fst p q).app _ (ψ s)) fun t => (hψ t).1)
    (V.lift (fun s => (pullback.snd p q).app _ (ψ s)) fun t => (hψ t).2)
    (hB _ _ fun s => by simp only [comp_app_apply, U.lift_app, V.lift_app, pullback_cond_app])
  lift_app ψ hψ s := pullback_ext'
    (by rw [← comp_app_apply, pullback.lift_fst, U.lift_app])
    (by rw [← comp_app_apply, pullback.lift_snd, V.lift_app])

theorem sep_tensor {M N : SSet.{u}} (hM : Sep M) (hN : Sep N) : Sep (M ⊗ N) := by
  intro S θ ψ agree
  refine CartesianMonoidalCategory.hom_ext _ _ (hM _ _ fun s => ?_) (hN _ _ fun s => ?_) <;>
    simp only [comp_app_apply, agree]

/-- The simplex of `L ⊗ S` with components `l` and `s`. -/
abbrev pair {L S : SSet.{u}} {d : ℕ} (l : L _⦋d⦌) (s : S _⦋d⦌) :
    (L ⊗ S) _⦋d⦌ :=
  (l, s)

theorem vtx_pair {L S : SSet.{u}} {d : ℕ} (l : L _⦋d⦌) (s : S _⦋d⦌)
    (j : Fin (d + 1)) :
    vtx (pair l s) j = pair (vtx l j) (vtx s j) :=
  rfl

theorem whiskerLeft_app_pair {L S W : SSet.{u}} (θ : S ⟶ W) {d : ℕ}
    (l : L _⦋d⦌) (s : S _⦋d⦌) :
    (L ◁ θ).app _ (pair l s) = pair l (θ.app _ s) :=
  rfl

/-- Data exhibiting `H` as an exponential `W^L`, that is, as a representing object for the maps
`L ⊗ - ⟶ W`. -/
structure ExpData (H L W : SSet.{u}) where
  /-- Transposition of maps. -/
  Φ {S : SSet.{u}} : (S ⟶ H) ≃ (L ⊗ S ⟶ W)
  nat {S S' : SSet.{u}} (θ : S ⟶ S') (ψ : S' ⟶ H) :
    Φ (θ ≫ ψ) = L ◁ θ ≫ Φ ψ

namespace ExpData

variable {H L W : SSet.{u}} (D : ExpData H L W)

/-- Evaluation of a vertex of `W^L` at a vertex of `L`. -/
def ev (l : L _⦋0⦌) (x : H _⦋0⦌) : W _⦋0⦌ :=
  (D.Φ (yonedaEquiv.symm x)).app _ (pair l pt)

theorem Φ_app {S : SSet.{u}} (θ : S ⟶ H) (l : L _⦋0⦌) (s : S _⦋0⦌) :
    (D.Φ θ).app _ (pair l s) = D.ev l (θ.app _ s) := by
  unfold ev
  rw [← yonedaEquiv_symm_comp', D.nat, comp_app_apply, whiskerLeft_app_pair,
    yonedaEquiv_symm_app_zero]

theorem ext₀ (hW : Sep W) {x x' : H _⦋0⦌}
    (same : ∀ l, D.ev l x = D.ev l x') : x = x' := by
  have transposes : D.Φ (yonedaEquiv.symm x) = D.Φ (yonedaEquiv.symm x') := by
    refine hW _ _ fun s => ?_
    rw [show s = pair s.1 s.2 from rfl, D.Φ_app, D.Φ_app, yonedaEquiv_symm_app_zero,
      yonedaEquiv_symm_app_zero, same]
  exact yonedaEquiv.symm.injective (D.Φ.injective transposes)

theorem rel_ev (T : Thin W) (x : H _⦋0⦌) (l : L _⦋1⦌) :
    T.R (D.ev (vtx l 0) x) (D.ev (vtx l 1) x) := by
  have along := T.rel_app (D.Φ (yonedaEquiv.symm x)) (pair l (degEdge pt))
  rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge] at along
  exact along

/-- If `W` is thin, so is an exponential `W^L`, with the pointwise relation on vertices. -/
def thin (T : Thin W) :
    Thin H where
  R x z := ∀ l, T.R (D.ev l x) (D.ev l z)
  sep S θ ψ agree := D.Φ.injective (T.sep _ _ fun s => by
    rw [show s = pair s.1 s.2 from rfl, D.Φ_app, D.Φ_app, agree])
  rel s l := by
    have along := T.rel_app (D.Φ (𝟙 H)) (pair (degEdge l) s)
    rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge, D.Φ_app, D.Φ_app] at along
    exact along
  trans hxy hyz l := T.trans (hxy l) (hyz l)
  lift {S} ψ hψ := D.Φ.symm (T.lift (fun s : (L ⊗ S) _⦋0⦌ => D.ev s.1 (ψ s.2)) fun t =>
    T.trans (hψ t.2 (vtx t.1 0)) (D.rel_ev T (ψ (vtx t.2 1)) t.1))
  lift_app ψ hψ s := D.ext₀ T.sep fun l => by
    rw [← D.Φ_app, Equiv.apply_symm_apply, T.lift_app]

/-- The vertex of `W^L` that corresponds to a map `L ⟶ W`. -/
def vert (θ : L ⟶ W) : H _⦋0⦌ :=
  yonedaEquiv (D.Φ.symm (fst L Δ[0] ≫ θ))

theorem ev_vert (θ : L ⟶ W) (l : L _⦋0⦌) :
    D.ev l (D.vert θ) = θ.app _ l := by
  unfold ev vert
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rfl

end ExpData

/-- The exponential structure on the internal hom `ihom L W`. -/
def expIhom (L W : SSet.{u}) :
    ExpData ((ihom L).obj W) L W where
  Φ := Equiv.mk uncurry curry curry_uncurry uncurry_curry
  nat θ ψ := uncurry_natural_left θ ψ

/-- The exponential structure on the simplicial hom `sHom L W`. -/
def expSHom (L W : SSet.{u}) :
    ExpData (sHom L W) L W where
  Φ {S} := (Functor.functorHomEquiv L W S).trans (Functor.homObjEquiv L W S)
  nat _ _ := rfl

theorem expIhom_ev {L W : SSet.{u}} (l : L _⦋0⦌)
    (x : ((ihom L).obj W) _⦋0⦌) :
    (expIhom L W).ev l x = ((ihom.ev L).app W).app _ (pair l x) := by
  unfold ExpData.ev
  change (uncurry (yonedaEquiv.symm x)).app _ (pair l pt) = _
  rw [uncurry_eq, comp_app_apply,
    whiskerLeft_app_pair, yonedaEquiv_symm_app_zero]

theorem lift_const_ev_app {L W : SSet.{u}} (l : L _⦋0⦌)
    (x : ((ihom L).obj W) _⦋0⦌) :
    (lift (const l) (𝟙 _) ≫ (ihom.ev L).app W).app _ x = (expIhom L W).ev l x := by
  rw [expIhom_ev]
  change ((ihom.ev L).app W).app _ (pair ((const l).app _ x) x) = _
  rw [const_app_zero]

/-- The edge from `a` to `b` that a relation `R a b` gives in a thin simplicial set. -/
def edgeMap {W : SSet.{u}} (T : Thin W) {a b : W _⦋0⦌} (hab : T.R a b) :
    Δ[1] ⟶ W :=
  T.lift (fun v => if stdSimplex.obj₀Equiv v = 0 then a else b) fun s => by
    have ordered : stdSimplex.obj₀Equiv (vtx s 0) ≤ stdSimplex.obj₀Equiv (vtx s 1) :=
      stdSimplex.monotone_apply s (Fin.zero_le 1)
    generalize stdSimplex.obj₀Equiv (vtx s 0) = i at *
    generalize stdSimplex.obj₀Equiv (vtx s 1) = j at *
    fin_cases i <;> fin_cases j <;> simp_all [T.refl]

theorem edgeMap_zero {W : SSet.{u}} (T : Thin W) {a b : W _⦋0⦌}
    (hab : T.R a b) :
    (edgeMap T hab).app _ (stdSimplex.obj₀Equiv.symm 0) = a := by
  unfold edgeMap
  rw [T.lift_app]
  simp only [Equiv.apply_symm_apply, if_pos]

theorem edgeMap_one {W : SSet.{u}} (T : Thin W) {a b : W _⦋0⦌}
    (hab : T.R a b) :
    (edgeMap T hab).app _ (stdSimplex.obj₀Equiv.symm 1) = b := by
  unfold edgeMap
  rw [T.lift_app]
  simp only [Equiv.apply_symm_apply]
  rfl

/-- In a thin simplicial set, a vertex below every vertex is initial. -/
theorem isHomInitial_of_thin {W : SSet.{u}} (T : Thin W)
    (a : W _⦋0⦌) (least : ∀ x, T.R a x) :
    IsHomInitial W a := by
  intro b
  let D := expIhom Δ[1] W
  let leg (j : Fin 2) : (ihom Δ[1]).obj W ⟶ W :=
    lift (const (stdSimplex.obj₀Equiv.symm j)) (𝟙 _) ≫ (ihom.ev Δ[1]).app W
  let ends : (ihom Δ[1]).obj W ⟶ W ⊗ W := lift (leg 0) (leg 1)
  let base : Δ[0] ⟶ W ⊗ W := lift (const a) (const b)
  change trivialFibrations (toUnit (pullback ends base))
  have onLeg (j : Fin 2) (y : ((ihom Δ[1]).obj W) _⦋0⦌) :
      (leg j).app _ y = D.ev (stdSimplex.obj₀Equiv.symm j) y :=
    lift_const_ev_app _ y
  have onEnds (y : ((ihom Δ[1]).obj W) _⦋0⦌) :
      ends.app _ y = pair (D.ev (stdSimplex.obj₀Equiv.symm 0) y)
        (D.ev (stdSimplex.obj₀Equiv.symm 1) y) :=
    Prod.ext (onLeg 0 y) (onLeg 1 y)
  have onBase (o : (Δ[0] : SSet.{u}) _⦋0⦌) : base.app _ o = pair a b :=
    Prod.ext (@const_app_zero Δ[0] W a o) (@const_app_zero Δ[0] W b o)
  -- Vertices of the mapping space are paths with the prescribed endpoints.
  have thinHom : Thin (pullback ends base) :=
    thinPullback ends base (D.thin T) thinPoint (sep_tensor T.sep T.sep)
  have fixed (r : (pullback ends base) _⦋0⦌) :
      D.ev (stdSimplex.obj₀Equiv.symm 0) ((pullback.fst ends base).app _ r) = a ∧
        D.ev (stdSimplex.obj₀Equiv.symm 1) ((pullback.fst ends base).app _ r) = b := by
    have meet := pullback_cond_app ends base r
    rw [onEnds, onBase] at meet
    exact ⟨congrArg Prod.fst meet, congrArg Prod.snd meet⟩
  have unique (r t : (pullback ends base) _⦋0⦌) : r = t := by
    refine pullback_ext' (D.ext₀ T.sep fun l => ?_) ((eq_pt _).trans (eq_pt _).symm)
    rcases stdSimplex.obj₀Equiv.symm.surjective l with ⟨j, rfl⟩
    fin_cases j
    · exact (fixed r).1.trans (fixed t).1.symm
    · exact (fixed r).2.trans (fixed t).2.symm
  -- There is such a path, since `a` lies below `b`.
  let arrow := edgeMap T (least b)
  have starts : D.ev (stdSimplex.obj₀Equiv.symm 0) (D.vert arrow) = a := by
    rw [D.ev_vert, edgeMap_zero]
  have stops : D.ev (stdSimplex.obj₀Equiv.symm 1) (D.vert arrow) = b := by
    rw [D.ev_vert, edgeMap_one]
  let path : (pullback ends base) _⦋0⦌ :=
    pullbackVertex (D.vert arrow) pt (by rw [onEnds, onBase, starts, stops])
  have contractible : IsIso (toUnit (pullback ends base)) :=
    ⟨⟨thinHom.lift (fun _ => path) fun _ => thinHom.refl _,
      thinHom.sep _ _ fun _ => unique _ _,
      CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _⟩⟩
  refine MorphismProperty.rlp_of_isIso _ _

theorem ExpData.ev_symm_app {H L W S : SSet.{u}} (D : ExpData H L W)
    (θ : L ⊗ S ⟶ W) (l : L _⦋0⦌) (s : S _⦋0⦌) :
    D.ev l ((D.Φ.symm θ).app _ s) = θ.app _ (pair l s) := by
  rw [← D.Φ_app, Equiv.apply_symm_apply]

theorem expIhom_ev_map {L W V : SSet.{u}} (θ : W ⟶ V)
    (l : L _⦋0⦌) (x : ((ihom L).obj W) _⦋0⦌) :
    (expIhom L V).ev l (((ihom L).map θ).app _ x) =
      θ.app _ ((expIhom L W).ev l x) := by
  have natural := NatTrans.congr_app (ihom.ev_naturality L θ) (op ⦋0⦌)
  rw [expIhom_ev, expIhom_ev]
  exact ConcreteCategory.congr_hom natural (@pair L ((ihom L).obj W) 0 l x)

theorem evS_evVertex (W : SSet.{u}) (j : Fin 2)
    (z : (sHom Δ[1] W) _⦋0⦌) :
    (expSHom Δ[0] W).ev pt ((W.evVertex j).app _ z) =
      (expSHom Δ[1] W).ev (stdSimplex.obj₀Equiv.symm j) z := by
  change (expSHom Δ[1] W).ev
    ((const (stdSimplex.obj₀Equiv.symm j) : Δ[0] ⟶ Δ[1]).app _ pt) z = _
  rw [const_app_zero]

theorem evS_toE (W : SSet.{u}) (w : W _⦋0⦌) :
    (expSHom Δ[0] W).ev pt (W.toEHomStdSimplexZero.app _ w) = w := by
  have acts : ∃ θ : op ⦋0⦌ ⟶ op ⦋0⦌,
      (expSHom Δ[0] W).ev pt (W.toEHomStdSimplexZero.app _ w) = W.map θ w := ⟨_, rfl⟩
  obtain ⟨θ, viaθ⟩ := acts
  have trivialθ : θ = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [viaθ, trivialθ, Functor.map_id_apply]

section Cocone

variable {L W : SSet.{u}} (f : L ⟶ W)

theorem cocone_leg (s : (coconeSpace f) _⦋0⦌) (l : L _⦋0⦌) :
    (expSHom Δ[1] W).ev (stdSimplex.obj₀Equiv.symm 0) ((expIhom L _).ev l (coconeLegs s)) =
        f.app _ l ∧
      (expSHom Δ[1] W).ev (stdSimplex.obj₀Equiv.symm 1) ((expIhom L _).ev l (coconeLegs s)) =
        coconeApex s := by
  have square := pullback_cond_app _ _ s
  have asVert : diagramVertex (f ≫ W.toEHomStdSimplexZero) =
      (expIhom L (sHom Δ[0] W)).vert (f ≫ W.toEHomStdSimplexZero) := rfl
  refine ⟨?_, ?_⟩
  · have atSource : ((ihom L).map (W.evVertex 0)).app _ (coconeLegs s) =
        (const (diagramVertex (f ≫ W.toEHomStdSimplexZero))).app _ (coconeApex s) :=
      congrArg Prod.fst square
    have image :=
      congrArg (fun x => (expSHom Δ[0] W).ev pt ((expIhom L _).ev l x)) atSource
    dsimp only at image
    rw [expIhom_ev_map, evS_evVertex, const_app_zero, asVert, ExpData.ev_vert,
      comp_app_apply, evS_toE] at image
    exact image
  · have atTarget : ((ihom L).map (W.evVertex 1)).app _ (coconeLegs s) =
        ((expIhom L (sHom Δ[0] W)).Φ.symm
          (snd L W ≫ W.toEHomStdSimplexZero)).app _ (coconeApex s) :=
      congrArg Prod.snd square
    have image :=
      congrArg (fun x => (expSHom Δ[0] W).ev pt ((expIhom L _).ev l x)) atTarget
    dsimp only at image
    rw [expIhom_ev_map, evS_evVertex, ExpData.ev_symm_app, comp_app_apply] at image
    exact image.trans (evS_toE W _)

variable (T : Thin W)

/-- The space of cocones under a diagram in a thin simplicial set is thin. -/
def thinCocone :
    Thin (coconeSpace f) :=
  thinPullback _ _
    (ExpData.thin (expIhom L _) (ExpData.thin (expSHom Δ[1] W) T)) T
    (sep_tensor
      (ExpData.thin (expIhom L _) (ExpData.thin (expSHom Δ[0] W) T)).sep
      (ExpData.thin (expIhom L _) (ExpData.thin (expSHom Δ[0] W) T)).sep)

/-- To relate two cocones over a thin simplicial set, it is enough to relate their apexes. -/
theorem thinCocone_rel (s t : (coconeSpace f) _⦋0⦌)
    (below : T.R (coconeApex s) (coconeApex t)) :
    (thinCocone f T).R s t := by
  refine ⟨fun l v => ?_, below⟩
  rcases stdSimplex.obj₀Equiv.symm.surjective v with ⟨j, rfl⟩
  change T.R
    ((expSHom Δ[1] W).ev _ ((expIhom L _).ev l (coconeLegs s)))
    ((expSHom Δ[1] W).ev _ ((expIhom L _).ev l (coconeLegs t)))
  have legs (r : (coconeSpace f) _⦋0⦌) := cocone_leg f r l
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · rw [(legs s).1, (legs t).1]
    exact T.refl _
  · rw [(legs s).2, (legs t).2]
    exact below

/-- A cocone over a thin simplicial set is a colimit if its apex is below the apexes of all
cocones. -/
theorem isColimitCocone_of_thin (s : (coconeSpace f) _⦋0⦌)
    (below : ∀ t : (coconeSpace f) _⦋0⦌,
      T.R (coconeApex s) (coconeApex t)) :
    IsColimitCocone s :=
  isHomInitial_of_thin (thinCocone f T) s fun t => thinCocone_rel f T s t (below t)

variable (a : W _⦋0⦌) (above : ∀ l : L _⦋0⦌, T.R (f.app _ l) a)

/-- The legs of a cocone with apex `a`: the edges `f l ⟶ a`, as a family indexed by `L`. -/
def legsMap :
    L ⟶ sHom Δ[1] W :=
  ((expSHom Δ[1] W).thin T).lift
    (fun l => (expSHom Δ[1] W).vert (edgeMap T (above l)))
    fun e v => by
      rcases stdSimplex.obj₀Equiv.symm.surjective v with ⟨j, rfl⟩
      obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · rw [ExpData.ev_vert, ExpData.ev_vert, edgeMap_zero, edgeMap_zero]
        exact T.rel_app f e
      · rw [ExpData.ev_vert, ExpData.ev_vert, edgeMap_one, edgeMap_one]
        exact T.refl a

theorem legsMap_ev (l : L _⦋0⦌) (j : Fin 2) :
    (expSHom Δ[1] W).ev (stdSimplex.obj₀Equiv.symm j)
        ((expIhom L _).ev l ((expIhom L _).vert (legsMap f T a above))) =
      if j = 0 then f.app _ l else a := by
  rw [ExpData.ev_vert, legsMap]
  erw [Thin.lift_app]
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · rw [ExpData.ev_vert, edgeMap_zero]
    rfl
  · rw [ExpData.ev_vert, edgeMap_one]
    rfl

theorem mkCocone_cond :
    (lift ((ihom L).map (W.evVertex 0)) ((ihom L).map (W.evVertex 1))).app _
        ((expIhom L _).vert (legsMap f T a above)) =
      (lift (const (diagramVertex (f ≫ W.toEHomStdSimplexZero)))
        (curry (snd L W ≫ W.toEHomStdSimplexZero))).app _ a := by
  have asVert : diagramVertex (f ≫ W.toEHomStdSimplexZero) =
      (expIhom L (sHom Δ[0] W)).vert (f ≫ W.toEHomStdSimplexZero) := rfl
  have atSource :
      ((ihom L).map (W.evVertex 0)).app _ ((expIhom L _).vert (legsMap f T a above)) =
        (const (diagramVertex (f ≫ W.toEHomStdSimplexZero))).app _ a := by
    refine (expIhom L _).ext₀
      (ExpData.thin (expSHom Δ[0] W) T).sep fun l => ?_
    refine (expSHom Δ[0] W).ext₀ T.sep fun v => ?_
    rw [eq_pt v, expIhom_ev_map, evS_evVertex, legsMap_ev, const_app_zero, asVert,
      ExpData.ev_vert, comp_app_apply, evS_toE]
    rfl
  have atTarget :
      ((ihom L).map (W.evVertex 1)).app _ ((expIhom L _).vert (legsMap f T a above)) =
        ((expIhom L (sHom Δ[0] W)).Φ.symm
          (snd L W ≫ W.toEHomStdSimplexZero)).app _ a := by
    refine (expIhom L _).ext₀
      (ExpData.thin (expSHom Δ[0] W) T).sep fun l => ?_
    refine (expSHom Δ[0] W).ext₀ T.sep fun v => ?_
    rw [eq_pt v, expIhom_ev_map, evS_evVertex, legsMap_ev,
      ExpData.ev_symm_app, comp_app_apply, evS_toE]
    rfl
  refine Prod.ext ?_ ?_
  exacts [atSource, atTarget]

/-- The cocone with apex `a`, where `a` is a vertex of a thin simplicial set that lies above all
vertices of the diagram. -/
def mkCocone :
    (coconeSpace f) _⦋0⦌ :=
  pullbackVertex (ExpData.vert (expIhom L _) (legsMap f T a above)) a
    (mkCocone_cond f T a above)

theorem coconeApex_mkCocone :
    coconeApex (mkCocone f T a above) = a :=
  pullbackVertex_snd _ _ _

end Cocone

theorem vtx_yonedaEquiv {S : SSet.{u}} {d : ℕ} (θ : Δ[d] ⟶ S)
    (j : Fin (d + 1)) :
    vtx (yonedaEquiv θ) j = θ.app _ (stdSimplex.obj₀Equiv.symm j) := by
  rw [← yonedaEquiv_symm_app_vtx, Equiv.symm_apply_apply]

/-- The face `δ 1` of an edge is its vertex `0`, the source. -/
theorem δ_one_eq_vtx {S : SSet.{u}} (s : S _⦋1⦌) :
    S.δ 1 s = vtx s 0 := by
  change S.map (SimplexCategory.δ 1).op s = vtx s 0
  rw [SimplexCategory.δ_one_eq_const]
  rfl

/-- The face `δ 0` of an edge is its vertex `1`, the target. -/
theorem δ_zero_eq_vtx {S : SSet.{u}} (s : S _⦋1⦌) :
    S.δ 0 s = vtx s 1 := by
  change S.map (SimplexCategory.δ 0).op s = vtx s 1
  rw [SimplexCategory.δ_zero_eq_const]
  rfl

/-- The apex of a cocone over a thin simplicial set lies above every vertex of the
diagram. -/
theorem rel_coconeApex {L W : SSet.{u}} {f : L ⟶ W} (T : Thin W)
    (s : (coconeSpace f) _⦋0⦌) (l : L _⦋0⦌) :
    T.R (f.app _ l) (coconeApex s) := by
  have along := (expSHom Δ[1] W).rel_ev T
    ((expIhom L _).ev l (coconeLegs s)) (yonedaEquiv (𝟙 Δ[1]))
  obtain ⟨source, target⟩ := cocone_leg f s l
  rw [vtx_yonedaEquiv, vtx_yonedaEquiv] at along
  erw [source, target] at along
  exact along

/-- The edge `s ⟶ t` between cocones over a thin simplicial set that is given by the relation
between their apexes. -/
def coconeEdge {L W : SSet.{u}} {f : L ⟶ W} (T : Thin W)
    (s t : (coconeSpace f) _⦋0⦌)
    (below : T.R (coconeApex s) (coconeApex t)) :
    (coconeSpace f) _⦋1⦌ :=
  yonedaEquiv
    (edgeMap (thinCocone f T) (thinCocone_rel f T s t below))

theorem coconeEdge_src {L W : SSet.{u}} {f : L ⟶ W} (T : Thin W)
    (s t : (coconeSpace f) _⦋0⦌)
    (below : T.R (coconeApex s) (coconeApex t)) :
    (coconeSpace f).δ 1 (coconeEdge T s t below) = s := by
  rw [coconeEdge, δ_one_eq_vtx, vtx_yonedaEquiv]
  exact edgeMap_zero (thinCocone f T) _

theorem coconeEdge_tgt {L W : SSet.{u}} {f : L ⟶ W} (T : Thin W)
    (s t : (coconeSpace f) _⦋0⦌)
    (below : T.R (coconeApex s) (coconeApex t)) :
    (coconeSpace f).δ 0 (coconeEdge T s t below) = t := by
  rw [coconeEdge, δ_zero_eq_vtx, vtx_yonedaEquiv]
  exact edgeMap_one (thinCocone f T) _

theorem Thin.rel_map {S W : SSet.{u}} (U : Thin S) (V : Thin W)
    (θ : S ⟶ W) {a b : S _⦋0⦌} (hab : U.R a b) :
    V.R (θ.app _ a) (θ.app _ b) := by
  have along := V.rel_app θ (yonedaEquiv (edgeMap U hab))
  rwa [vtx_yonedaEquiv, vtx_yonedaEquiv, edgeMap_zero, edgeMap_one] at along

theorem expSHom_ev_map {L W V : SSet.{u}} (θ : W ⟶ V)
    (l : L _⦋0⦌) (x : (sHom L W) _⦋0⦌) :
    (expSHom L V).ev l (((ihom L).map θ).app _ x) =
      θ.app _ ((expSHom L W).ev l x) :=
  expIhom_ev_map θ l x

/-- A map `θ` between thin simplicial sets sends a cocone `s` to a colimit as soon as the image of
the apex of `s` lies below the apexes of all cocones under the image diagram. -/
theorem mapsToColimit_of_thin {L S W : SSet.{u}} {f : L ⟶ S}
    (U : Thin S) (V : Thin W) (θ : S ⟶ W) (s : (coconeSpace f) _⦋0⦌)
    (below : ∀ t : (coconeSpace (f ≫ θ)) _⦋0⦌,
      V.R (θ.app _ (coconeApex s)) (coconeApex t)) :
    MapsToColimit θ s := by
  have above (l : L _⦋0⦌) : V.R ((f ≫ θ).app _ l) (θ.app _ (coconeApex s)) :=
    U.rel_map V θ (rel_coconeApex U s l)
  refine ⟨mkCocone (f ≫ θ) V _ above, coconeApex_mkCocone _ _ _ _, ?legs, ?colimit⟩
  case colimit =>
    refine isColimitCocone_of_thin _ V _ fun t => ?_
    rw [coconeApex_mkCocone]
    exact below t
  -- Edges of `W` are determined by their endpoints, so it is enough to compare those.
  refine (expIhom L _).ext₀
    (ExpData.thin (expSHom Δ[1] W) V).sep fun l => ?_
  refine (expSHom Δ[1] W).ext₀ V.sep fun v => ?_
  rcases stdSimplex.obj₀Equiv.symm.surjective v with ⟨j, rfl⟩
  have moved :
      (expIhom L (sHom Δ[1] W)).ev l
          (((ihom L).map ((ihom Δ[1]).map θ)).app _ (coconeLegs s)) =
        ((ihom Δ[1]).map θ).app _
          ((expIhom L (sHom Δ[1] S)).ev l (coconeLegs s)) :=
    expIhom_ev_map _ l _
  rw [moved, expSHom_ev_map]
  have made := cocone_leg _ (mkCocone (f ≫ θ) V _ above) l
  have given := cocone_leg f s l
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · rw [made.1, given.1]
    rfl
  · rw [made.2, given.2, coconeApex_mkCocone]

/-- A function on vertices that agrees at the two ends of each edge is constant on the
vertices of every simplex. -/
theorem const_on_simplex {S : SSet.{u}} {J : Type*} (ψ : S _⦋0⦌ → J)
    (hψ : ∀ s : S _⦋1⦌, ψ (vtx s 0) = ψ (vtx s 1))
    {d : ℕ} (t : S _⦋d⦌) (j : Fin (d + 1)) :
    ψ (vtx t j) = ψ (vtx t 0) := by
  have along := hψ (S.map (SimplexCategory.mkOfLe 0 j (Fin.zero_le j)).op t)
  rw [vtx_map, vtx_map] at along
  exact along.symm

/-- Suppose `D` is separated and both endpoints of each of its edges coincide. Then `D` is thin over
equality: a vertex function that is constant along edges extends to the map sending a simplex to
the degenerate simplex at the common value of its vertices. -/
def thinOfDiscrete {D : SSet.{u}} (sepD : Sep D)
    (loops : ∀ s : D _⦋1⦌, vtx s 0 = vtx s 1) :
    Thin D where
  R a b := a = b
  sep := sepD
  rel := loops
  trans := Eq.trans
  lift {S} ψ hψ :=
    { app c := ↾fun t =>
        D.map (SimplexCategory.const c.unop ⦋0⦌ 0).op (ψ (vtx t 0))
      naturality := by
        rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ θ
        refine ConcreteCategory.hom_ext _ _ fun t => ?_
        change D.map _ (ψ (vtx (S.map θ t) 0)) =
          D.map θ (D.map _ (ψ (vtx t 0)))
        rw [show θ = θ.unop.op from rfl, vtx_map,
          const_on_simplex ψ hψ t, ← Functor.map_comp_apply,
          ← op_comp]
        congr 2 }
  lift_app ψ hψ s := by
    change D.map _ (ψ (vtx s 0)) = ψ s
    exact (vtx_zero (ψ (vtx s 0)) 0).trans (congrArg ψ (vtx_zero s 0))

/-- The fibre `C = C^⊗_⟨1⟩` of `C^⊗ = N(∫ sumFunctor) → N(Assoc^⊗)`. -/
abbrev IntC :
    SSet.{0} :=
  monoidalUnderlying MoritaDegenerate.intQ

/-- An edge of `C^⊗` is determined by its two endpoints and its image in `N(Assoc^⊗)`. -/
theorem intTotal_edge_ext
    {s t : MoritaDegenerate.intTotal _⦋1⦌}
    (source : vtx s 0 = vtx t 0)
    (target : vtx s 1 = vtx t 1)
    (base : MoritaDegenerate.intQ.app _ s =
      MoritaDegenerate.intQ.app _ t) :
    s = t := by
  obtain ⟨a, b, φ, rfl⟩ := ComposableArrows.mk₁_surjective s
  obtain ⟨a', b', χ, rfl⟩ := ComposableArrows.mk₁_surjective t
  have sameSource : a = a' := congrArg nerveEquiv source
  have sameTarget : b = b' := congrArg nerveEquiv target
  subst sameSource sameTarget
  rw [MoritaDegenerate.intQ_mk₁',
    MoritaDegenerate.intQ_mk₁'] at base
  have arrows := congrArg
    (fun E : ComposableArrows Assoc 1 => Arrow.mk (E.map' 0 1))
    (congrArg ULift.down base)
  have values : φ.1 = χ.1 := (Arrow.mk_inj _ _).1 arrows
  have same : φ = χ := Subtype.ext values
  rw [same]

/-- An edge of `C^⊗` lying over the degenerate edge at `⟨1⟩` starts and ends at the same vertex. -/
theorem intTotal_edge_deg
    (s : MoritaDegenerate.intTotal _⦋1⦌)
    (base : MoritaDegenerate.intQ.app _ s =
      degEdge (assVertex 1)) :
    vtx s 0 = vtx s 1 := by
  obtain ⟨a, b, φ, rfl⟩ := ComposableArrows.mk₁_surjective s
  rw [MoritaDegenerate.intQ_mk₁'] at base
  obtain ⟨a₀, x⟩ := a
  obtain ⟨b₀, y⟩ := b
  have arrows : Arrow.mk φ.1 = Arrow.mk (𝟙 (MoritaDegenerate.assObj 1)) :=
    congrArg
      (fun E : ComposableArrows Assoc 1 => Arrow.mk (E.map' 0 1))
      (congrArg ULift.down base)
  obtain ⟨source, target, middle⟩ := (Arrow.mk_eq_mk_iff _ _).1 arrows
  change a₀ = MoritaDegenerate.assObj 1 at source
  change b₀ = MoritaDegenerate.assObj 1 at target
  subst source target
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at middle
  have moved : MoritaDegenerate.sumFunctor.map φ.1 x = y := φ.2
  rw [middle, FunctorToTypes.map_id_apply] at moved
  subst moved
  rfl

/-- Maps into `C` are determined by their values on vertices. -/
theorem sep_intC : Sep IntC := by
  intro S θ ψ agree
  have toPoint : θ ≫ pullback.snd _ _ = ψ ≫ pullback.snd _ _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  refine pullback.hom_ext
    (MoritaDegenerate.nerve_hom_ext fun s => intTotal_edge_ext ?_ ?_ ?_) toPoint
  · rw [← vtx_app, ← vtx_app, comp_app_apply,
      comp_app_apply, agree]
  · rw [← vtx_app, ← vtx_app, comp_app_apply,
      comp_app_apply, agree]
  · have base := congrArg
      (fun r => (r ≫ const (X := Δ[0]) (assVertex 1)).app _ s) toPoint
    simp only [Category.assoc, ← pullback.condition] at base
    exact base

/-- The two endpoints of any edge of `C` coincide. -/
theorem intC_edge (s : IntC _⦋1⦌) :
    vtx s 0 = vtx s 1 := by
  refine pullback_ext' ?_
    ((eq_pt _).trans (eq_pt _).symm)
  rw [vtx_app, vtx_app]
  exact intTotal_edge_deg _ (by rw [pullback_cond_app]; rfl)

/-- `C` is the discrete category `ℤ`, hence thin over equality. -/
def thinIntC :
    Thin IntC :=
  thinOfDiscrete sep_intC intC_edge

/-- The simplicial set `N(Δ)^op`. -/
abbrev DeltaOp :
    SSet.{0} :=
  nerve (AsSmall.{0} SimplexCategoryᵒᵖ)

/-- The object `⦋0⦌`, as a vertex of `N(Δ)^op`. -/
def deltaOpZero :
    DeltaOp _⦋0⦌ :=
  nerveEquiv.symm (AsSmall.up.obj (op ⦋0⦌))

/-- Each vertex `v` of `N(Δ)^op` is joined to `⦋0⦌` by an edge `v → ⦋0⦌`, namely the one given by
the map `⦋0⦌ → v` of `Δ` with value `0`. -/
theorem exists_edge_deltaOpZero
    (v : DeltaOp _⦋0⦌) :
    ∃ s : DeltaOp _⦋1⦌, vtx s 0 = v ∧ vtx s 1 = deltaOpZero := by
  refine ⟨ComposableArrows.mk₁
    (X₀ := AsSmall.up.obj (AsSmall.down.obj (nerveEquiv v)))
    (X₁ := AsSmall.up.obj (op ⦋0⦌))
    (AsSmall.up.map
      (SimplexCategory.const ⦋0⦌
        (AsSmall.down.obj (nerveEquiv v)).unop 0).op),
    nerveEquiv.injective rfl, nerveEquiv.injective ?_⟩
  rw [deltaOpZero, Equiv.apply_symm_apply]
  rfl

/-- Diagrams `N(Δ)^op → C` take the same value at every vertex. -/
theorem const_on_deltaOp
    (f : DeltaOp ⟶ IntC) (v : DeltaOp _⦋0⦌) :
    f.app _ v = f.app _ deltaOpZero := by
  obtain ⟨s, source, target⟩ := exists_edge_deltaOpZero v
  have along := thinIntC.rel_app f s
  rw [source, target] at along
  exact along

/-- Geometric realisations, i.e. colimits indexed by `N(Δ)^op`, exist in `C`: a diagram is constant
and its value is the colimit. -/
theorem admits_deltaOp : AdmitsColimitsOfShape IntC DeltaOp := fun f => by
  refine ⟨mkCocone f thinIntC (f.app _ deltaOpZero) (const_on_deltaOp f),
    isColimitCocone_of_thin f thinIntC _ fun t => ?_⟩
  exact (coconeApex_mkCocone f thinIntC _ (const_on_deltaOp f)).trans
    (rel_coconeApex thinIntC t deltaOpZero)

/-- Geometric realisations are preserved by any map `C → C`. -/
theorem preserves_deltaOp (θ : IntC ⟶ IntC) :
    PreservesColimitCoconesOfShape θ DeltaOp :=
  fun f s _ =>
    mapsToColimit_of_thin thinIntC thinIntC θ s fun t => by
      have given : f.app _ deltaOpZero = coconeApex s :=
        rel_coconeApex thinIntC s deltaOpZero
      have image : (f ≫ θ).app _ deltaOpZero = coconeApex t :=
        rel_coconeApex thinIntC t deltaOpZero
      change θ.app _ (coconeApex s) = coconeApex t
      rw [← given]
      exact image

/-- The pair `((ℤ, +), 0)` as an object of `Cat^Alg_∞(K)`, where `K = {N(Δ)^op}` (Lurie, Higher
Algebra, Construction 4.8.3.24; its hypothesis `N(Δ)^op ∈ K` holds for this `K`). The monoidal
category is the discrete `(ℤ, +)`, presented by `C^⊗ = N(∫ sumFunctor) → N(Assoc^⊗)`. It has
geometric realisations, since `N(Δ)^op` is connected and so every diagram is constant with its
value as colimit; the functors `c ⊗ -` and `- ⊗ c` preserve them. The algebra is the unit `A = 0`.
Catalogue: qt-con-the-functor-theta-cat-alg-infty-k-cat-mod-infty-k-sending-c. -/
def intGeomRealPair :
    MonoidalAlgebraPair.{0}
      {nerve (AsSmall.{0} SimplexCategoryᵒᵖ)} where
  total := MoritaDegenerate.intTotal
  q := MoritaDegenerate.intQ
  isMonoidal :=
    MoritaDegenerate.isMonoidal_intQ
  colimitComplete J hJ := by
    rw [Set.mem_singleton_iff.1 hJ]
    exact admits_deltaOp
  distributes J hJ T x := by
    rw [Set.mem_singleton_iff.1 hJ]
    constructor
    · exact preserves_deltaOp _
    · exact preserves_deltaOp _
  algebra :=
    MoritaDegenerate.intAlgebra

/-- The comparison `(B^op).toSSet ⟶ (B.toSSet)^op`, which does nothing to the simplices. -/
def subcomplexOpTo {S : SSet.{u}} (B : S.Subcomplex) :
    B.op.toSSet ⟶ B.toSSet.op where
  app _ := ↾fun t =>
    opObjEquiv.symm (⟨opObjEquiv t.1, t.2⟩ : B.toSSet.obj _)

theorem opIso_inv_opIso_inv
    {d : ℕ} {c : SimplexCategoryᵒᵖ} (s : Δ[d].obj c) :
    opObjEquiv
        ((stdSimplex.opIso.{u} ⦋d⦌).inv.app c
          (opObjEquiv
            ((stdSimplex.opIso.{u} ⦋d⦌).inv.app c s))) =
      s := by
  induction c using Opposite.rec with | op e => ?_
  induction e using SimplexCategory.rec with | _ k => ?_
  refine SSet.stdSimplex.ext _ _ (fun a => ?_)
  change (((s a.rev.rev)).rev).rev = s a
  simp

/-- Quasi-categories are closed under passing to the opposite. By Mathlib's `op_horn` one has
`Λ[d, j]^op ≅ Λ[d, j.rev]`, so filling an inner horn `Λ[d, j] ⟶ S^op` amounts to filling an inner
horn `Λ[d, j.rev] ⟶ S`. -/
theorem quasicategory_op (S : SSet.{u}) [Quasicategory S] :
    Quasicategory S.op where
  hornFilling' d j θ₀ above below := by
    have revAbove : 0 < j.rev := by
      rw [Fin.lt_def] at below ⊢
      simp [Fin.val_rev] at below ⊢
      omega
    have revBelow : j.rev < Fin.last (d + 2) := by
      rw [Fin.lt_def] at above ⊢
      simp [Fin.val_rev] at above ⊢
      omega
    have inHorn : ∀ (c : SimplexCategoryᵒᵖ) (t : Δ[d + 2].obj c),
        t ∈ Λ[d + 2, j.rev].obj c →
        (stdSimplex.opIso.{u} ⦋d + 2⦌).inv.app c t ∈ Λ[d + 2, j].op.obj c := by
      intro c t ht
      rw [← op_horn] at ht
      exact ht
    -- the given horn, transported to a horn in `S`
    let ψ₀ : Λ[d + 2, j.rev].toSSet ⟶ S :=
      Subcomplex.lift
        (Λ[d + 2, j.rev].ι ≫ (stdSimplex.opIso.{u} ⦋d + 2⦌).inv)
        (by rintro c _ ⟨t, rfl⟩; exact inHorn c t.1 t.2) ≫
        subcomplexOpTo _ ≫ opFunctor.map θ₀ ≫
        opFunctorCompOpFunctorIso.hom.app S
    obtain ⟨ψ, fills⟩ := Quasicategory.hornFilling revAbove revBelow ψ₀
    refine ⟨(stdSimplex.opIso.{u} ⦋d + 2⦌).inv ≫ opFunctor.map ψ, ?_⟩
    ext c t
    have ht : opObjEquiv ((stdSimplex.opIso.{u} ⦋d + 2⦌).inv.app c t.1) ∈
        Λ[d + 2, j.rev].obj c := by
      rw [← op_horn]
      change _ ∈ Λ[d + 2, j].obj c
      exact (congrArg (· ∈ Λ[d + 2, j].obj c) (opIso_inv_opIso_inv t.1)).mpr t.2
    have value : ψ.app c (opObjEquiv ((stdSimplex.opIso.{u} ⦋d + 2⦌).inv.app c t.1)) =
        ψ₀.app c ⟨_, ht⟩ := by
      rw [fills]
      rfl
    change _ = opObjEquiv.symm (ψ.app c
      (opObjEquiv ((stdSimplex.opIso.{u} ⦋d + 2⦌).inv.app c t.1)))
    rw [value]
    change _ = θ₀.app c ⟨_, _⟩
    congr 1
    exact Subtype.ext (opIso_inv_opIso_inv t.1).symm

/-- The self-map of the topological simplex that reverses the order of the vertices. -/
def revTop (c : SimplexCategory) :
    C(_root_.stdSimplex ℝ (Fin (c.len + 1)),
      _root_.stdSimplex ℝ (Fin (c.len + 1))) :=
  ⟨_root_.stdSimplex.map Fin.rev,
    _root_.stdSimplex.continuous_map _⟩

theorem revTop_revTop (c : SimplexCategory)
    (p : _root_.stdSimplex ℝ (Fin (c.len + 1))) :
    revTop c (revTop c p) = p := by
  change _root_.stdSimplex.map _ (_root_.stdSimplex.map _ p) = p
  rewrite [_root_.stdSimplex.map_comp_apply]
  convert _root_.stdSimplex.map_id_apply p
  funext a
  simp

/-- The map `Sing(Y)^op ⟶ Sing(Y)` precomposing a singular simplex `s` with the reversal of
vertices: `s ↦ s ∘ rev`. -/
def revSing :
    TopCat.toSSet.{u} ⋙ opFunctor ⟶ TopCat.toSSet where
  app Y :=
    { app c := ↾fun s => (Y.toSSetObjEquiv c).symm
        ((Y.toSSetObjEquiv c (opObjEquiv s)).comp (revTop c.unop))
      naturality {c e} θ := by
        ext s
        apply (Y.toSSetObjEquiv e).injective
        ext p
        change Y.toSSetObjEquiv _ ((TopCat.toSSet.obj Y).map
          (SimplexCategory.rev.map θ.unop).op (opObjEquiv s)) (revTop e.unop p) =
          Y.toSSetObjEquiv _ ((TopCat.toSSet.obj Y).map θ.unop.op _) p
        rw [TopCat.toSSetObjEquiv_naturality_apply,
          TopCat.toSSetObjEquiv_naturality_apply]
        change Y.toSSetObjEquiv _ (opObjEquiv s) (_root_.stdSimplex.map _
          (_root_.stdSimplex.map _ p)) = Y.toSSetObjEquiv _ (opObjEquiv s)
          (_root_.stdSimplex.map _ (_root_.stdSimplex.map _ p))
        rw [_root_.stdSimplex.map_comp_apply,
          _root_.stdSimplex.map_comp_apply]
        congr 2
        funext a
        exact (congrArg (fun b => (θ.unop.toOrderHom b).rev) (Fin.rev_rev a) :) }
  naturality Y Z φ := by
    ext c s
    rfl

theorem revSing_revSing (Y : TopCat.{u}) {c : SimplexCategoryᵒᵖ}
    (s : (TopCat.toSSet.obj Y).obj c) :
    (revSing.app Y).app c
        (opObjEquiv.symm
          ((revSing.app Y).app c (opObjEquiv.symm s))) =
      s := by
  apply (Y.toSSetObjEquiv c).injective
  ext p
  change Y.toSSetObjEquiv c s (revTop _ (revTop _ p)) = _
  rw [revTop_revTop]

/-- The map `|S^op| ⟶ |S|` corresponding under the adjunction to the composite
`S^op ⟶ Sing|S|^op ⟶ Sing|S|`, whose second map is `revSing`. -/
def realizeOpApp (S : SSet.{u}) :
    |S.op| ⟶ |S| :=
  (sSetTopAdj.homEquiv _ _).symm
    (opFunctor.map (sSetTopAdj.unit.app S) ≫ revSing.app _)

theorem homEquiv_realizeOpApp_comp (S : SSet.{u})
    {Y : TopCat.{u}} (φ : |S| ⟶ Y) :
    sSetTopAdj.homEquiv _ _ (realizeOpApp S ≫ φ) =
      opFunctor.map (sSetTopAdj.homEquiv _ _ φ) ≫ revSing.app Y := by
  have natural := revSing.naturality φ
  rw [Adjunction.homEquiv_naturality_right,
    realizeOpApp, Equiv.apply_symm_apply, Adjunction.homEquiv_unit,
    Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg _ natural

theorem homEquiv_toTop_map {S W : SSet.{u}} (θ : W ⟶ S) :
    sSetTopAdj.homEquiv _ _ (SSet.toTop.map θ) =
      θ ≫ sSetTopAdj.unit.app S := by
  have natural := sSetTopAdj.unit.naturality θ
  rw [Adjunction.homEquiv_unit]
  exact natural.symm

/-- The maps `|S^op| ⟶ |S|` assembled into a natural transformation. -/
def realizeOpHom :
    opFunctor ⋙ SSet.toTop.{u} ⟶ SSet.toTop where
  app := realizeOpApp
  naturality S W θ := by
    apply Equiv.injective (sSetTopAdj.homEquiv _ _)
    change sSetTopAdj.homEquiv _ _ (SSet.toTop.map (opFunctor.map θ) ≫ realizeOpApp W) =
      sSetTopAdj.homEquiv _ _ (realizeOpApp S ≫ SSet.toTop.map θ)
    rw [homEquiv_realizeOpApp_comp,
      Adjunction.homEquiv_naturality_left,
      realizeOpApp, Equiv.apply_symm_apply,
      homEquiv_toTop_map,
      Functor.map_comp, Category.assoc]

theorem realizeOpApp_op (S : SSet.{u}) :
    realizeOpApp S.op ≫ realizeOpApp S =
      SSet.toTop.map (opFunctorCompOpFunctorIso.hom.app S) := by
  apply Equiv.injective (sSetTopAdj.homEquiv _ _)
  rw [homEquiv_realizeOpApp_comp,
    homEquiv_toTop_map,
    realizeOpApp, Equiv.apply_symm_apply]
  ext c s
  exact revSing_revSing _ _

instance (S : SSet.{u}) :
    IsIso (realizeOpApp S) := by
  refine ⟨SSet.toTop.map (opFunctorCompOpFunctorIso.inv.app S) ≫
    realizeOpApp S.op, ?_, ?_⟩
  · have natural := realizeOpHom.naturality (opFunctorCompOpFunctorIso.inv.app S)
    change SSet.toTop.map (opFunctor.map _) ≫ realizeOpApp _ =
      realizeOpApp S ≫ _ at natural
    rw [← Category.assoc, ← natural, Category.assoc,
      show realizeOpApp ((opFunctor ⋙ opFunctor).obj S) ≫ realizeOpApp S.op = _ from
        realizeOpApp_op S.op, ← Functor.map_comp]
    rw [show opFunctor.map (opFunctorCompOpFunctorIso.inv.app S) ≫
      opFunctorCompOpFunctorIso.hom.app S.op = 𝟙 _ by ext; rfl]
    exact SSet.toTop.map_id _
  · rw [Category.assoc, realizeOpApp_op,
      ← Functor.map_comp, Iso.inv_hom_id_app]
    exact SSet.toTop.map_id _

/-- The natural isomorphism `|S^op| ≅ |S|`. -/
def realizeOp :
    opFunctor ⋙ SSet.toTop.{u} ≅ SSet.toTop :=
  haveI : ∀ S, IsIso (realizeOpHom.{u}.app S) := fun S =>
    inferInstanceAs (IsIso (realizeOpApp S))
  haveI : IsIso realizeOpHom.{u} :=
    NatIso.isIso_of_isIso_app _
  asIso realizeOpHom

theorem realizeOp_vertex (S : SSet.{u}) (s : S _⦋0⦌) :
    SSet.toTop.map (yonedaEquiv.symm (opObjEquiv.symm s)) ≫
        (realizeOp.app S).hom =
      SSet.toTop.map (yonedaEquiv.symm s) := by
  -- it suffices to compare the adjunct maps into `Sing|S|`
  apply Equiv.injective (sSetTopAdj.homEquiv _ _)
  change sSetTopAdj.homEquiv _ _
    (_ ≫ realizeOpApp S) = _
  rw [Adjunction.homEquiv_naturality_left, realizeOpApp,
    Equiv.apply_symm_apply, homEquiv_toTop_map]
  -- both sides are now vertices of `Sing|S|`, that is, points
  apply Equiv.injective yonedaEquiv
  rewrite [yonedaEquiv_comp, yonedaEquiv_comp,
    Equiv.apply_symm_apply]
  apply Equiv.injective (TopCat.toSSetObjEquiv _ _)
  ext q
  rw [Equiv.apply_symm_apply]
  change TopCat.toSSetObjEquiv _ _
      ((TopCat.toSSetObjEquiv _ _).symm
        ((TopCat.toSSetObjEquiv _ _ ((sSetTopAdj.unit.app S).app _ s)).comp
          (revTop _))) q = _
  rw [Equiv.apply_symm_apply]
  change TopCat.toSSetObjEquiv _ _ _ (revTop _ q) = _
  have onlyPoint : revTop _ q = q := Subsingleton.elim (revTop _ q) q
  rw [onlyPoint]

/-- The map `coherentIso ⟶ coherentIso^op` which reads the vertices backwards and exchanges the
two objects `0` and `1`. The edge `hom` is sent to itself. -/
def isoFlip :
    coherentIso.{u} ⟶ coherentIso.op where
  app c := ↾fun G => opObjEquiv.symm
    (Codiscrete.functor fun j : Fin (c.unop.len + 1) =>
      (⟨!(G.obj j.rev).as.down⟩ : ULift Bool))
  naturality c e θ := by
    ext G
    refine CategoryTheory.Functor.ext (fun j => ?_) (fun _ _ _ => rfl)
    change Codiscrete.mk (⟨!(G.obj ((θ.unop.toOrderHom) j.rev)).as.down⟩ : ULift Bool) =
      Codiscrete.mk ⟨!(G.obj ((θ.unop.toOrderHom) j.rev).rev.rev).as.down⟩
    rw [Fin.rev_rev]

theorem isoFlip_hom :
    isoFlip.app (op ⦋1⦌) coherentIso.hom.edge = opObjEquiv.symm
      coherentIso.hom.edge := by
  refine CategoryTheory.Functor.ext (fun j => ?_) (fun _ _ _ => rfl)
  fin_cases j <;> rfl

/-- The opposite `F^op` of a simplex `F` of `sHom S W`, given by precomposing with `rev`. -/
def homOp {S W : SSet.{u}} {c : SimplexCategoryᵒᵖ}
    (s : (sHom S W).obj c) :
    (sHom S.op W.op).obj c where
  app e ψ := s.app e (SimplexCategory.rev.map ψ.unop).op
  naturality {e e'} θ ψ := by
    change S.map (SimplexCategory.rev.map θ.unop).op ≫
        s.app e' (SimplexCategory.rev.map (θ.unop ≫ ψ.unop)).op =
      _ ≫ W.map (SimplexCategory.rev.map θ.unop).op
    rw [Functor.map_comp, op_comp]
    exact s.naturality _ _

/-- Undoes `homOp`: from a simplex of `sHom S^op W^op` back to one of `sHom S W`. -/
def homUnop {S W : SSet.{u}} {c : SimplexCategoryᵒᵖ}
    (t : (sHom S.op W.op).obj c) :
    (sHom S W).obj c where
  app e ψ := t.app e (SimplexCategory.rev.map ψ.unop).op
  naturality {e e'} θ ψ := by
    have source : S.map θ = S.op.map (SimplexCategory.rev.map θ.unop).op := by
      change _ = S.map
        (SimplexCategory.rev.map (SimplexCategory.rev.map θ.unop)).op
      rewrite [SimplexCategory.rev_map_rev_map]
      rfl
    have target : W.map θ = W.op.map (SimplexCategory.rev.map θ.unop).op := by
      change _ = W.map
        (SimplexCategory.rev.map (SimplexCategory.rev.map θ.unop)).op
      rewrite [SimplexCategory.rev_map_rev_map]
      rfl
    change S.map θ ≫ t.app e' (SimplexCategory.rev.map (θ.unop ≫ ψ.unop)).op =
      t.app e _ ≫ W.map θ
    rw [Functor.map_comp, op_comp, source, target]
    exact t.naturality _ _

theorem homUnop_homOp {S W : SSet.{u}} {c : SimplexCategoryᵒᵖ}
    (s : (sHom S W).obj c) :
    homUnop (homOp s) = s := by
  refine Functor.functorHom_ext (fun e θ => ?_)
  have back := SimplexCategory.rev_map_rev_map θ.unop
  change s.app e (SimplexCategory.rev.map (SimplexCategory.rev.map θ.unop)).op = _
  rewrite [back]
  rfl

theorem homOp_homUnop {S W : SSet.{u}} {c : SimplexCategoryᵒᵖ}
    (t : (sHom S.op W.op).obj c) :
    homOp (homUnop t) = t := by
  refine Functor.functorHom_ext (fun e θ => ?_)
  have back := SimplexCategory.rev_map_rev_map θ.unop
  change t.app e (SimplexCategory.rev.map (SimplexCategory.rev.map θ.unop)).op = _
  rewrite [back]
  rfl

/-- The simplicial map `sHom S W ⟶ (sHom S^op W^op)^op` whose components are `homOp`. -/
def sHomOpMap (S W : SSet.{u}) :
    sHom S W ⟶ (sHom S.op W.op).op where
  app _ := ↾fun s => opObjEquiv.symm (homOp s)
  naturality c d θ := by
    ext s
    refine Functor.functorHom_ext (fun e ψ => ?_)
    change s.app e (θ ≫ (SimplexCategory.rev.map ψ.unop).op) =
      s.app e (SimplexCategory.rev.map (ψ.unop ≫ SimplexCategory.rev.map θ.unop)).op
    rewrite [Functor.map_comp, SimplexCategory.rev_map_rev_map]
    rfl

/-- The simplicial map `sHom S^op W^op ⟶ (sHom S W)^op` whose components are `homUnop`. -/
def sHomUnopMap (S W : SSet.{u}) :
    sHom S.op W.op ⟶ (sHom S W).op where
  app _ := ↾fun s => opObjEquiv.symm (homUnop s)
  naturality c d θ := by
    ext s
    refine Functor.functorHom_ext (fun e ψ => ?_)
    change s.app e (θ ≫ (SimplexCategory.rev.map ψ.unop).op) =
      s.app e (SimplexCategory.rev.map (ψ.unop ≫ SimplexCategory.rev.map θ.unop)).op
    rewrite [Functor.map_comp, SimplexCategory.rev_map_rev_map]
    rfl

/-- Cores are respected by maps into an opposite: under `S ⟶ W^op`, simplices in the core of `S`
land in the core of `W`. -/
theorem mem_coherentCore_op {S W : SSet.{u}} (θ : S ⟶ W.op)
    {c : SimplexCategoryᵒᵖ} {s : S.obj c}
    (hs : s ∈ (coherentCore S).obj c) :
    opObjEquiv (θ.app c s) ∈ (coherentCore W).obj c := by
  intro edge
  obtain ⟨ψ, hψ⟩ := hs (SimplexCategory.rev.map edge)
  -- `isoFlip` turns the witness for the reversed edge around
  refine ⟨isoFlip ≫ opFunctor.map (ψ ≫ θ) ≫ opFunctorCompOpFunctorIso.hom.app W, ?_⟩
  change θ.app _ (ψ.app _ (opObjEquiv (isoFlip.app _ coherentIso.hom.edge))) = _
  rw [isoFlip_hom]
  change θ.app _ (ψ.app _ coherentIso.hom.edge) = _
  rw [hψ]
  have natural := NatTrans.naturality_apply θ (SimplexCategory.rev.map edge).op s
  refine natural.trans ?_
  change W.map (SimplexCategory.rev.map (SimplexCategory.rev.map edge)).op (θ.app c s) =
    W.map edge.op (θ.app c s)
  rewrite [SimplexCategory.rev_map_rev_map]
  rfl

/-- The involution on objects: `R(P)` is the opposite quasi-category `P^op`. -/
def opK (P : QCat.KanCore.{u}) :
    QCat.KanCore.{u} :=
  haveI := (show QCat.{u} from P).property
  (⟨(show QCat.{u} from P).obj.op,
    quasicategory_op _⟩ : QCat.{u})

theorem op_op_sset (S : SSet.{u}) : S.op.op = S := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun c d θ => ?_)
  ext s
  change S.map (SimplexCategory.rev.map (SimplexCategory.rev.map θ.unop)).op s = _
  rewrite [SimplexCategory.rev_map_rev_map]
  rfl

theorem opK_opK (P : QCat.KanCore.{u}) : opK (opK P) = P := by
  have underlying := op_op_sset (show QCat.{u} from P).obj
  exact ObjectProperty.FullSubcategory.ext underlying

/-- Sending `F` to `F^op` identifies `Map(P, Q)` with `Map(R(P), R(Q))^op`. -/
def mapOpK (P Q : QCat.KanCore.{u}) :
    (P ⟶[SSet] Q) ≅ (opK P ⟶[SSet] opK Q).op where
  hom :=
    { app c := ↾fun s => opObjEquiv.symm
        (⟨homOp s.1,
          mem_coherentCore_op (sHomOpMap _ _) s.2⟩ : (opK P ⟶[SSet] opK Q).obj c)
      naturality c d θ := by
        ext s
        apply Subtype.ext
        refine Functor.functorHom_ext (fun e ψ => ?_)
        change s.1.app e (θ ≫ (SimplexCategory.rev.map ψ.unop).op) =
          s.1.app e (SimplexCategory.rev.map (ψ.unop ≫ SimplexCategory.rev.map θ.unop)).op
        rewrite [Functor.map_comp, SimplexCategory.rev_map_rev_map]
        rfl }
  inv :=
    { app c := ↾fun s =>
        (⟨homUnop (opObjEquiv s).1,
          mem_coherentCore_op (sHomUnopMap _ _) (opObjEquiv s).2⟩ : (P ⟶[SSet] Q).obj c)
      naturality c d θ := by
        ext s
        apply Subtype.ext
        refine Functor.functorHom_ext (fun e ψ => ?_)
        change (opObjEquiv s).1.app e
            ((SimplexCategory.rev.map θ.unop).op ≫ (SimplexCategory.rev.map ψ.unop).op) =
          (opObjEquiv s).1.app e (SimplexCategory.rev.map (ψ.unop ≫ θ.unop)).op
        rw [Functor.map_comp, op_comp] }
  hom_inv_id := by
    ext c s
    exact Subtype.ext (homUnop_homOp s.1)
  inv_hom_id := by
    ext c s
    exact Subtype.ext (homOp_homUnop (opObjEquiv s).1)

theorem mapOpK_app (P Q : QCat.KanCore.{u}) {d : ℕ}
    (s : (P ⟶[SSet] Q) _⦋d⦌) :
    (opObjEquiv ((mapOpK P Q).hom.app _ s)).1 =
      sHomOpSimplex
        (Iso.refl (show QCat.{u} from opK P).obj)
        (Iso.refl (show QCat.{u} from opK Q).obj) s.1 := by
  refine Functor.functorHom_ext (fun _ _ => ?_)
  rfl

/-- The comparison `𝟙 ⟶ 𝟙^op`, which leaves every simplex unchanged. -/
def unitOp :
    𝟙_ SSet.{u} ⟶ (𝟙_ SSet.{u}).op where
  app _ := ↾fun t => opObjEquiv.symm t

instance :
    Subsingleton |𝟙_ SSet.{u}| :=
  (TopCat.homeoOfIso
    (SSet.toTop.mapIso
      (isTerminalTensorUnit.uniqueUpToIso
        stdSimplex.isTerminalObj₀))).injective.subsingleton

theorem unitOp_realizeOpApp :
    SSet.toTop.map unitOp.{u} ≫
      realizeOpApp (𝟙_ SSet.{u}) = 𝟙 _ := by
  ext q
  exact Subsingleton.elim _ _

theorem realizeOpApp_naturality {S W : SSet.{u}} (θ : W ⟶ S) :
    realizeOpApp W ≫ SSet.toTop.map θ =
      SSet.toTop.map (opFunctor.map θ) ≫ realizeOpApp S := by
  have natural := realizeOpHom.naturality θ
  exact natural.symm

theorem eHomEquiv_mapOpK {P Q : QCat.KanCore.{u}} (θ : P ⟶ Q) :
    eHomEquiv SSet θ ≫ (mapOpK P Q).hom =
      unitOp ≫ opFunctor.map
        (eHomEquiv SSet (C := QCat.KanCore.{u})
          (ObjectProperty.homMk
            ((Iso.refl (show QCat.{u} from opK P).obj).hom ≫
              opFunctor.map θ.hom ≫
                (Iso.refl (show QCat.{u} from opK Q).obj).inv))) := by
  ext c s
  apply Subtype.ext
  refine Functor.functorHom_ext (fun _ _ => ?_)
  rfl

theorem opHom_vertex' {P Q : QCat.KanCore.{u}} (θ : P ⟶ Q) :
    SSet.toTop.map (eHomEquiv SSet θ) ≫
        (SSet.toTop.mapIso (mapOpK P Q) ≪≫ realizeOp.app _).hom =
      SSet.toTop.map
        (eHomEquiv SSet (C := QCat.KanCore.{u})
          (ObjectProperty.homMk
            ((Iso.refl (show QCat.{u} from opK P).obj).hom ≫
              opFunctor.map θ.hom ≫
                (Iso.refl (show QCat.{u} from opK Q).obj).inv))) := by
  change SSet.toTop.map _ ≫
    SSet.toTop.map (mapOpK P Q).hom ≫ realizeOpApp _ = _
  rw [← Functor.map_comp_assoc, eHomEquiv_mapOpK,
    Functor.map_comp, Category.assoc, ← realizeOpApp_naturality,
    ← Category.assoc, unitOp_realizeOpApp]
  exact Category.id_comp _

theorem comp_mapOpK (P Q T : QCat.KanCore.{u}) :
    (((mapOpK P Q).hom ⊗ₘ (mapOpK Q T).hom) ≫
        (Functor.Monoidal.μIso opFunctor _ _).hom) ≫ opFunctor.map
          (eComp SSet (opK P) (opK Q) (opK T)) =
      eComp SSet P Q T ≫ (mapOpK P T).hom := by
  ext c ⟨s, t⟩
  apply Subtype.ext
  refine Functor.functorHom_ext (fun _ _ => ?_)
  rfl

theorem opHom_comp' (P Q T : QCat.KanCore.{u}) :
    SSet.toTop.map
        (((mapOpK P Q).hom ⊗ₘ (mapOpK Q T).hom) ≫
          (Functor.Monoidal.μIso opFunctor _ _).hom) ≫ (realizeOp.app _).hom ≫
            SSet.toTop.map (eComp SSet (opK P) (opK Q) (opK T)) =
      SSet.toTop.map (eComp SSet P Q T) ≫
        (SSet.toTop.mapIso (mapOpK P T) ≪≫ realizeOp.app _).hom := by
  change _ ≫ realizeOpApp _ ≫ _ =
    _ ≫ SSet.toTop.map _ ≫ realizeOpApp _
  -- once `realizeOpApp` stands last on both sides, the claim is simplicial
  rw [realizeOpApp_naturality, ← Category.assoc, ← Functor.map_comp,
    ← Category.assoc, ← Functor.map_comp, comp_mapOpK]

theorem eq_eqToHom_of_heq {S W : SSet.{u}} (same : S = W) (θ : S ⟶ W)
    (hθ : ∀ c s, HEq (θ.app c s) s) :
    θ = eqToHom same := by
  subst same
  ext c s
  have fixed := hθ c s
  exact eq_of_heq fixed

theorem heq_of_app {P P' Q Q' : QCat.KanCore.{u}}
    (hP : P' = P) (hQ : Q' = Q) {c : SimplexCategoryᵒᵖ}
    (s : (P' ⟶[SSet] Q').obj c) (t : (P ⟶[SSet] Q).obj c)
    (agree : ∀ e θ, HEq (s.1.app e θ) (t.1.app e θ)) :
    HEq s t := by
  subst hP
  subst hQ
  apply heq_of_eq
  exact Subtype.ext (Functor.functorHom_ext fun e θ => eq_of_heq (agree e θ))

theorem mapOpK_involutive (P Q : QCat.KanCore.{u}) :
    (mapOpK P Q).hom ≫
        opFunctor.map (mapOpK (opK P) (opK Q)).hom ≫
          opFunctorCompOpFunctorIso.hom.app _ =
      eqToHom (by rw [opK_opK P, opK_opK Q]; rfl) := by
  apply eq_eqToHom_of_heq
  intro c s
  refine heq_of_app (opK_opK P) (opK_opK Q) _ _ (fun e θ => heq_of_eq ?_)
  change s.1.app e (SimplexCategory.rev.map (SimplexCategory.rev.map θ.unop)).op = s.1.app e θ
  rewrite [SimplexCategory.rev_map_rev_map]
  rfl

theorem realizeOpApp_twice {S W Z : SSet.{u}}
    (θ : S ⟶ W.op) (ψ : W ⟶ Z.op) :
    SSet.toTop.map θ ≫ realizeOpApp W ≫
        SSet.toTop.map ψ ≫ realizeOpApp Z =
      SSet.toTop.map
        (θ ≫ opFunctor.map ψ ≫ opFunctorCompOpFunctorIso.hom.app Z) := by
  rw [← Category.assoc (realizeOpApp W), realizeOpApp_naturality,
    Category.assoc, realizeOpApp_op,
    Functor.map_comp, Functor.map_comp]

theorem opHom_opHom' (P Q : QCat.KanCore.{u}) :
    (SSet.toTop.mapIso (mapOpK P Q) ≪≫ realizeOp.app _).hom ≫
        (SSet.toTop.mapIso (mapOpK (opK P) (opK Q)) ≪≫ realizeOp.app _).hom =
      eqToHom (by rw [opK_opK P, opK_opK Q]) := by
  change SSet.toTop.map (mapOpK P Q).hom ≫
    realizeOpApp _ ≫
      SSet.toTop.map (mapOpK (opK P) (opK Q)).hom ≫
        realizeOpApp _ = _
  rw [realizeOpApp_twice, mapOpK_involutive, eqToHom_map]

/-- The topological category `|Cat∞^Δ|` together with the involution `R = (-)^op` that takes
opposites (Lurie, Higher Algebra, Remark 2.4.2.7). Composition is the realisation `|eComp|`; on
objects `R(C) = C^op`, with `opIso` the identity; the homeomorphism `|K^op| ≅ |K|` reverses
topological simplices; and on `Fun(C, D)^≃` the involution acts by `F ↦ F^op`.
Catalogue: qt-con-topological-model-cat-of-cat-and-the-opposite-category-invol. -/
def topologicalModel :
    QCat.TopologicalModel.{u} where
  comp P Q T := SSet.toTop.map (eComp SSet P Q T)
  comp_realize _ _ _ := rfl
  op := opK
  opIso _ := Iso.refl _
  realizeOp := realizeOp
  realizeOp_vertex :=
    realizeOp_vertex
  mapOp := mapOpK
  mapOp_app := mapOpK_app
  opHom P Q := SSet.toTop.mapIso (mapOpK P Q) ≪≫ realizeOp.app _
  opHom_eq _ _ := rfl
  opHom_vertex θ := opHom_vertex' θ
  opHom_comp := opHom_comp'
  op_op := opK_opK
  opHom_opHom := opHom_opHom'

end QT.Witnesses.AlgebraicTopology.Quasicategory.Operad.MoritaCategory
