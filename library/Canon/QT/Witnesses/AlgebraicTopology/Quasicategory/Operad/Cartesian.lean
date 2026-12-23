import Canon.AlgebraicTopology.Quasicategory.Operad.Cartesian
import Mathlib.Data.ENat.Lattice

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed Limits Simplicial Opposite SimplicialCategory SSet

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Cartesian

/-- The vertex number `j` of a `d`-simplex `s`. -/
def vtx {S : SSet.{u}} {d : ℕ} (s : S _⦋d⦌) (j : Fin (d + 1)) :
    S _⦋0⦌ :=
  S.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ j).op s

theorem vtx_app {S S' : SSet.{u}} (p : S ⟶ S') {d : ℕ} (s : S _⦋d⦌)
    (j : Fin (d + 1)) : p.app _ (vtx s j) = vtx (p.app _ s) j := by
  unfold vtx
  exact NatTrans.naturality_apply p _ s

theorem vtx_map {S : SSet.{u}} {c d : ℕ} (r : ⦋c⦌ ⟶ ⦋d⦌) (s : S _⦋d⦌)
    (j : Fin (c + 1)) : vtx (S.map r.op s) j = vtx s (r.toOrderHom j) := by
  unfold vtx
  simp only [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]

theorem vtx_zero {S : SSet.{u}} (s : S _⦋0⦌) (j : Fin 1) :
    vtx s j = s := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [vtx, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

/-- The degenerate edge at the vertex `v`. -/
def degEdge {S : SSet.{u}} (v : S _⦋0⦌) : S _⦋1⦌ :=
  S.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v

theorem vtx_degEdge {S : SSet.{u}} (v : S _⦋0⦌) (j : Fin 2) :
    vtx (degEdge v) j = v := by
  unfold degEdge
  exact (vtx_map _ v j).trans (vtx_zero v _)

theorem yonedaEquiv_symm_app_vtx {S : SSet.{u}} {d : ℕ} (s : S _⦋d⦌)
    (j : Fin (d + 1)) :
    (yonedaEquiv.symm s).app _ (stdSimplex.obj₀Equiv.symm j) = vtx s j :=
  rfl

/-- We call a simplicial set `S` *separated* when maps into it are determined by their values on
vertices. -/
def Sep (S : SSet.{u}) : Prop :=
  ∀ ⦃B : SSet.{u}⦄ (p q : B ⟶ S), (∀ b : B _⦋0⦌, p.app _ b = q.app _ b) → p = q

theorem Sep.ext {S : SSet.{u}} (hS : Sep S) {d : ℕ} {s s' : S _⦋d⦌}
    (hs : ∀ j, vtx s j = vtx s' j) : s = s' := by
  refine yonedaEquiv.symm.injective (hS _ _ fun b => ?_)
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
  exact hs j

/-- Thinness of `S` over a transitive relation `R` on its vertices: `S` is separated, the endpoints
of each edge are related by `R`, and any function on vertices sending edges to related pairs
extends to a (necessarily unique) map into `S`. -/
structure Thin (S : SSet.{u}) where
  /-- The transitive relation between vertices of `S`. -/
  R : S _⦋0⦌ → S _⦋0⦌ → Prop
  sep : Sep S
  rel (w : S _⦋1⦌) : R (vtx w 0) (vtx w 1)
  trans {v₀ v₁ v₂ : S _⦋0⦌} : R v₀ v₁ → R v₁ v₂ → R v₀ v₂
  /-- The map extending a relation-preserving vertex function. -/
  lift {B : SSet.{u}} (m : B _⦋0⦌ → S _⦋0⦌)
    (hm : ∀ w : B _⦋1⦌, R (m (vtx w 0)) (m (vtx w 1))) : B ⟶ S
  lift_app {B : SSet.{u}} (m : B _⦋0⦌ → S _⦋0⦌)
    (hm : ∀ w : B _⦋1⦌, R (m (vtx w 0)) (m (vtx w 1))) (b : B _⦋0⦌) :
    (lift m hm).app _ b = m b

theorem Thin.refl {S : SSet.{u}} (t : Thin S) (v : S _⦋0⦌) :
    t.R v v := by
  have hv := t.rel (degEdge v)
  rw [vtx_degEdge, vtx_degEdge] at hv
  exact hv

theorem Thin.rel_app {B S : SSet.{u}} (t : Thin S) (p : B ⟶ S) (w : B _⦋1⦌) :
    t.R (p.app _ (vtx w 0)) (p.app _ (vtx w 1)) := by
  rw [vtx_app, vtx_app]
  exact t.rel (p.app _ w)

theorem nerve_vtx {O : Type u} [Preorder O] {d : ℕ} (s : (nerve O) _⦋d⦌)
    (j : Fin (d + 1)) : nerveEquiv (vtx s j) = s.obj j :=
  rfl

theorem nerve_ext {O : Type u} [Preorder O] {d : ℕ} {s s' : (nerve O) _⦋d⦌}
    (hs : ∀ j, s.obj j = s'.obj j) : s = s' := by
  refine _root_.CategoryTheory.Functor.ext hs ?_
  intro _ _ _
  exact Subsingleton.elim _ _

/-- Applying an edge-monotone vertex function to the vertices of a `d`-simplex gives a `d`-simplex
of the nerve. -/
def nerveLiftApp {O : Type u} [Preorder O] {B : SSet.{u}} (m : B _⦋0⦌ → O)
    (hm : ∀ w : B _⦋1⦌, m (vtx w 0) ≤ m (vtx w 1)) (d : ℕ) (s : B _⦋d⦌) :
    (nerve O) _⦋d⦌ :=
  Monotone.functor (f := fun j : Fin (d + 1) => m (vtx s j)) (fun j j' hj => by
    have hw := hm (B.map (SimplexCategory.mkOfLe j j' hj).op s)
    rw [vtx_map, vtx_map] at hw
    exact hw)

/-- Nerves of preorders are thin, over the order relation itself. -/
def thinNerve (O : Type u) [Preorder O] : Thin (nerve O) where
  R v₀ v₁ := nerveEquiv v₀ ≤ nerveEquiv v₁
  sep B p q hpq := by
    refine NatTrans.ext (funext fun c => ConcreteCategory.hom_ext _ _ fun s => ?_)
    refine nerve_ext fun j => ?_
    rw [← nerve_vtx, ← nerve_vtx, ← vtx_app, ← vtx_app, hpq]
  rel w := leOfHom (w.map (homOfLE (Fin.zero_le 1)))
  trans := le_trans
  lift {B} m hm :=
    { app c := ↾fun s => nerveLiftApp (fun b => nerveEquiv (m b)) hm c.unop.len s
      naturality := by
        rintro ⟨⟨c⟩⟩ ⟨⟨d⟩⟩ r
        refine ConcreteCategory.hom_ext _ _ fun s => ?_
        exact nerve_ext fun j => by
          show nerveEquiv (m (vtx (B.map r.unop.op s) j)) = nerveEquiv (m (vtx s _))
          rw [vtx_map]
          rfl }
  lift_app m hm b := by
    refine nerveEquiv.injective ?_
    show nerveEquiv (m (vtx b 0)) = nerveEquiv (m b)
    rw [vtx_zero]

/-- The unique vertex of the point `Δ[0]`. -/
abbrev pt :
    (Δ[0] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm 0

theorem eq_pt (v : (Δ[0] : SSet.{u}) _⦋0⦌) : v = pt :=
  stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)

theorem comp_app_apply {S₀ S₁ S₂ : SSet.{u}} (p : S₀ ⟶ S₁) (q : S₁ ⟶ S₂)
    {c : SimplexCategoryᵒᵖ} (s : S₀.obj c) :
    (p ≫ q).app _ s = q.app _ (p.app _ s) :=
  rfl

theorem const_app_zero {B S : SSet.{u}} (v : S _⦋0⦌) (b : B _⦋0⦌) :
    (const v : B ⟶ S).app _ b = v :=
  vtx_zero v 0

theorem yonedaEquiv_symm_app_zero {S : SSet.{u}} (v : S _⦋0⦌)
    (o : (Δ[0] : SSet.{u}) _⦋0⦌) : (yonedaEquiv.symm v).app _ o = v := by
  obtain rfl := eq_pt o
  exact (yonedaEquiv_symm_app_vtx v 0).trans (vtx_zero v 0)

theorem yonedaEquiv_symm_comp' {S S' : SSet.{u}} {d : ℕ} (s : S _⦋d⦌) (p : S ⟶ S') :
    yonedaEquiv.symm s ≫ p = yonedaEquiv.symm (p.app _ s) := by
  rw [Equiv.eq_symm_apply, yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- The point `Δ[0]` is thin, over the relation that always holds. -/
def thinPoint :
    Thin (Δ[0] : SSet.{u}) where
  R _ _ := True
  sep _ p q _ := stdSimplex.isTerminalObj₀.hom_ext p q
  rel _ := trivial
  trans _ _ := trivial
  lift {B} _ _ := stdSimplex.isTerminalObj₀.from B
  lift_app m _ b := (eq_pt _).trans (eq_pt (m b)).symm

theorem pullback_cond_app {S₁ S₂ S₀ : SSet.{u}} (p : S₁ ⟶ S₀) (q : S₂ ⟶ S₀)
    {c : SimplexCategoryᵒᵖ} (s : (pullback p q).obj c) :
    p.app _ ((pullback.fst p q).app _ s) = q.app _ ((pullback.snd p q).app _ s) := by
  have hc := NatTrans.congr_app (pullback.condition (f := p) (g := q)) c
  exact ConcreteCategory.congr_hom hc s

theorem pullback_ext' {S₁ S₂ S₀ : SSet.{u}} {p : S₁ ⟶ S₀} {q : S₂ ⟶ S₀} {d : ℕ}
    {s s' : (pullback p q) _⦋d⦌}
    (hfst : (pullback.fst p q).app _ s = (pullback.fst p q).app _ s')
    (hsnd : (pullback.snd p q).app _ s = (pullback.snd p q).app _ s') : s = s' := by
  refine yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
  · rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', hfst]
  · rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', hsnd]

/-- Two vertices with the same image in the base give a vertex of the pullback. -/
def pullbackVertex {S₁ S₂ S₀ : SSet.{u}} {p : S₁ ⟶ S₀} {q : S₂ ⟶ S₀}
    (v₁ : S₁ _⦋0⦌) (v₂ : S₂ _⦋0⦌) (hv : p.app _ v₁ = q.app _ v₂) :
    (pullback p q) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm v₁) (yonedaEquiv.symm v₂)
    (by rw [yonedaEquiv_symm_comp', hv, yonedaEquiv_symm_comp']))

theorem pullbackVertex_fst {S₁ S₂ S₀ : SSet.{u}} {p : S₁ ⟶ S₀} {q : S₂ ⟶ S₀}
    (v₁ : S₁ _⦋0⦌) (v₂ : S₂ _⦋0⦌) (hv : p.app _ v₁ = q.app _ v₂) :
    (pullback.fst p q).app _ (pullbackVertex v₁ v₂ hv) = v₁ := by
  unfold pullbackVertex
  rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

theorem pullbackVertex_snd {S₁ S₂ S₀ : SSet.{u}} {p : S₁ ⟶ S₀} {q : S₂ ⟶ S₀}
    (v₁ : S₁ _⦋0⦌) (v₂ : S₂ _⦋0⦌) (hv : p.app _ v₁ = q.app _ v₂) :
    (pullback.snd p q).app _ (pullbackVertex v₁ v₂ hv) = v₂ := by
  unfold pullbackVertex
  rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- Thinness passes to the pullback of two thin simplicial sets when the base is separated; the
relation is taken componentwise. -/
def thinPullback {S₁ S₂ S₀ : SSet.{u}} (p : S₁ ⟶ S₀) (q : S₂ ⟶ S₀)
    (t₁ : Thin S₁) (t₂ : Thin S₂) (h₀ : Sep S₀) : Thin (pullback p q) where
  R v w := t₁.R ((pullback.fst p q).app _ v) ((pullback.fst p q).app _ w) ∧
    t₂.R ((pullback.snd p q).app _ v) ((pullback.snd p q).app _ w)
  sep B a a' ha := by
    refine pullback.hom_ext (t₁.sep _ _ fun b => ?_) (t₂.sep _ _ fun b => ?_)
    · simp only [comp_app_apply, ha]
    · simp only [comp_app_apply, ha]
  rel w := ⟨t₁.rel_app (pullback.fst p q) w, t₂.rel_app (pullback.snd p q) w⟩
  trans r r' := ⟨t₁.trans r.1 r'.1, t₂.trans r.2 r'.2⟩
  lift m hm := pullback.lift (t₁.lift (fun b => (pullback.fst p q).app _ (m b)) fun w => (hm w).1)
    (t₂.lift (fun b => (pullback.snd p q).app _ (m b)) fun w => (hm w).2)
    (h₀ _ _ fun b => by simp only [comp_app_apply, t₁.lift_app, t₂.lift_app, pullback_cond_app])
  lift_app m hm b := by
    refine pullback_ext' ?_ ?_
    · rw [← comp_app_apply, pullback.lift_fst, t₁.lift_app]
    · rw [← comp_app_apply, pullback.lift_snd, t₂.lift_app]

theorem sep_tensor {S₁ S₂ : SSet.{u}} (h₁ : Sep S₁) (h₂ : Sep S₂) : Sep (S₁ ⊗ S₂) := by
  intro B p q hpq
  refine CartesianMonoidalCategory.hom_ext _ _ (h₁ _ _ fun b => ?_) (h₂ _ _ fun b => ?_)
  · simp only [comp_app_apply, hpq]
  · simp only [comp_app_apply, hpq]

/-- The simplex of `L ⊗ B` with components `l` and `b`. -/
abbrev pair {L B : SSet.{u}} {d : ℕ} (l : L _⦋d⦌) (b : B _⦋d⦌) :
    (L ⊗ B) _⦋d⦌ :=
  (l, b)

theorem vtx_pair {L B : SSet.{u}} {d : ℕ} (l : L _⦋d⦌) (b : B _⦋d⦌)
    (j : Fin (d + 1)) : vtx (pair l b) j = pair (vtx l j) (vtx b j) :=
  rfl

theorem whiskerLeft_app_pair {L B B' : SSet.{u}} (p : B ⟶ B') {d : ℕ}
    (l : L _⦋d⦌) (b : B _⦋d⦌) :
    (L ◁ p).app _ (pair l b) = pair l (p.app _ b) :=
  rfl

/-- Data exhibiting `P` as an exponential `S^L`: maps into `P` correspond naturally to maps
`L ⊗ - ⟶ S`. -/
structure ExpData (P L S : SSet.{u}) where
  /-- The bijection between maps into `P` and their transposes. -/
  Φ {B : SSet.{u}} : (B ⟶ P) ≃ (L ⊗ B ⟶ S)
  nat {B B' : SSet.{u}} (p : B ⟶ B') (q : B' ⟶ P) :
    Φ (p ≫ q) = L ◁ p ≫ Φ q

namespace ExpData

variable {P L S : SSet.{u}} (D : ExpData P L S)

/-- The value at a vertex `l` of `L` of a vertex `z` of the exponential. -/
def ev (l : L _⦋0⦌) (z : P _⦋0⦌) : S _⦋0⦌ :=
  (D.Φ (yonedaEquiv.symm z)).app _ (pair l pt)

theorem Φ_app {B : SSet.{u}} (p : B ⟶ P) (l : L _⦋0⦌) (b : B _⦋0⦌) :
    (D.Φ p).app _ (pair l b) = D.ev l (p.app _ b) := by
  have hb := D.nat (yonedaEquiv.symm b) p
  rw [yonedaEquiv_symm_comp'] at hb
  rw [ev, hb, comp_app_apply, whiskerLeft_app_pair, yonedaEquiv_symm_app_zero]

theorem ext₀ (hS : Sep S) {z z' : P _⦋0⦌}
    (hz : ∀ l, D.ev l z = D.ev l z') : z = z' := by
  have hΦ : D.Φ (yonedaEquiv.symm z) = D.Φ (yonedaEquiv.symm z') := by
    refine hS _ _ fun b => ?_
    rw [show b = pair b.1 b.2 from rfl, D.Φ_app, D.Φ_app, yonedaEquiv_symm_app_zero,
      yonedaEquiv_symm_app_zero, hz]
  exact yonedaEquiv.symm.injective (D.Φ.injective hΦ)

theorem rel_ev (t : Thin S) (z : P _⦋0⦌) (w : L _⦋1⦌) :
    t.R (D.ev (vtx w 0) z) (D.ev (vtx w 1) z) := by
  have hw := t.rel_app (D.Φ (yonedaEquiv.symm z)) (pair w (degEdge pt))
  rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge] at hw
  exact hw

/-- An exponential of a thin simplicial set is again thin, vertices being compared pointwise. -/
def thin (t : Thin S) : Thin P where
  R z z' := ∀ l, t.R (D.ev l z) (D.ev l z')
  sep B p q hpq := by
    refine D.Φ.injective (t.sep _ _ fun b => ?_)
    rw [show b = pair b.1 b.2 from rfl, D.Φ_app, D.Φ_app, hpq]
  rel w l := by
    have hw := t.rel_app (D.Φ (𝟙 P)) (pair (degEdge l) w)
    rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge, D.Φ_app, D.Φ_app] at hw
    exact hw
  trans r r' l := t.trans (r l) (r' l)
  lift {B} m hm := D.Φ.symm (t.lift (fun b : (L ⊗ B) _⦋0⦌ => D.ev b.1 (m b.2)) fun w =>
    t.trans (hm w.2 (vtx w.1 0)) (D.rel_ev t (m (vtx w.2 1)) w.1))
  lift_app m hm b := by
    refine D.ext₀ t.sep fun l => ?_
    rw [← D.Φ_app, Equiv.apply_symm_apply, t.lift_app]

/-- A map `L ⟶ S`, regarded as a vertex of the exponential `S^L`. -/
def vert (p : L ⟶ S) : P _⦋0⦌ :=
  yonedaEquiv (D.Φ.symm (fst L Δ[0] ≫ p))

theorem ev_vert (p : L ⟶ S) (l : L _⦋0⦌) :
    D.ev l (D.vert p) = p.app _ l := by
  rw [ev, vert, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rfl

end ExpData

/-- The internal hom `ihom L S` represents maps out of `L ⊗ -`, by currying. -/
def expIhom (L S : SSet.{u}) : ExpData ((ihom L).obj S) L S where
  Φ :=
    { toFun := uncurry
      invFun := curry
      left_inv := curry_uncurry
      right_inv := uncurry_curry }
  nat p q := uncurry_natural_left p q

/-- The simplicial hom `sHom L S` also represents maps out of `L ⊗ -`. -/
def expSHom (L S : SSet.{u}) : ExpData (sHom L S) L S where
  Φ {B} := (Functor.functorHomEquiv L S B).trans (Functor.homObjEquiv L S B)
  nat _ _ := rfl

theorem expIhom_ev {L S : SSet.{u}} (l : L _⦋0⦌) (z : ((ihom L).obj S) _⦋0⦌) :
    (expIhom L S).ev l z = ((ihom.ev L).app S).app _ (pair l z) := by
  show (uncurry (yonedaEquiv.symm z)).app _ (pair l pt) = _
  rw [uncurry_eq, comp_app_apply]
  rw [whiskerLeft_app_pair, yonedaEquiv_symm_app_zero]

theorem lift_const_ev_app {L S : SSet.{u}} (l : L _⦋0⦌) (z : ((ihom L).obj S) _⦋0⦌) :
    (lift (const l) (𝟙 _) ≫ (ihom.ev L).app S).app _ z = (expIhom L S).ev l z := by
  refine Eq.trans ?_ (expIhom_ev l z).symm
  show ((ihom.ev L).app S).app _ (pair ((const l).app _ z) z) = _
  rw [const_app_zero]

/-- Related vertices `v`, `v'` of a thin simplicial set are joined by an edge, given here as a map
out of `Δ[1]`. -/
def edgeMap {S : SSet.{u}} (t : Thin S) {v v' : S _⦋0⦌} (hv : t.R v v') :
    Δ[1] ⟶ S :=
  t.lift (fun b => if stdSimplex.obj₀Equiv b = 0 then v else v') fun w => by
    have hw : stdSimplex.obj₀Equiv (vtx w 0) ≤ stdSimplex.obj₀Equiv (vtx w 1) :=
      stdSimplex.monotone_apply w (Fin.zero_le 1)
    generalize stdSimplex.obj₀Equiv (vtx w 0) = j at *
    generalize stdSimplex.obj₀Equiv (vtx w 1) = j' at *
    fin_cases j <;> fin_cases j' <;> simp_all [t.refl]

theorem edgeMap_zero {S : SSet.{u}} (t : Thin S) {v v' : S _⦋0⦌} (hv : t.R v v') :
    (edgeMap t hv).app _ (stdSimplex.obj₀Equiv.symm 0) = v := by
  rw [edgeMap, t.lift_app]
  exact if_pos (Equiv.apply_symm_apply _ _)

theorem edgeMap_one {S : SSet.{u}} (t : Thin S) {v v' : S _⦋0⦌} (hv : t.R v v') :
    (edgeMap t hv).app _ (stdSimplex.obj₀Equiv.symm 1) = v' := by
  rw [edgeMap, t.lift_app]
  simp only [Equiv.apply_symm_apply]
  rfl

/-- A vertex of a thin simplicial set is initial as soon as it is related to every vertex. -/
theorem isHomInitial_of_thin {S : SSet.{u}} (t : Thin S) (v : S _⦋0⦌)
    (hv : ∀ v', t.R v v') : IsHomInitial S v := by
  intro v'
  let D := expIhom Δ[1] S
  let bd : (ihom Δ[1]).obj S ⟶ S ⊗ S := lift
    (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      (ihom.ev Δ[1]).app S)
    (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
      (ihom.ev Δ[1]).app S)
  let vv : Δ[0] ⟶ S ⊗ S := lift (const v) (const v')
  change trivialFibrations (toUnit (pullback bd vv))
  -- Both legs of the pullback on vertices.
  have bd_app (z : ((ihom Δ[1]).obj S) _⦋0⦌) : bd.app _ z =
      pair (D.ev (stdSimplex.obj₀Equiv.symm 0) z)
        (D.ev (stdSimplex.obj₀Equiv.symm 1) z) := by
    refine Prod.ext ?_ ?_
    · exact lift_const_ev_app _ z
    · exact lift_const_ev_app _ z
  have vv_app (b : (Δ[0] : SSet.{u}) _⦋0⦌) : vv.app _ b = pair v v' := by
    have h₁ : (const v : Δ[0] ⟶ S).app _ b = v := by rw [const_app_zero]
    have h₂ : (const v' : Δ[0] ⟶ S).app _ b = v' := by rw [const_app_zero]
    refine Prod.ext ?_ ?_
    · exact h₁
    · exact h₂
  -- The vertices of the pullback are the edges from `v` to `v'`.
  have ends_eq (y : (pullback bd vv) _⦋0⦌) :
      D.ev (stdSimplex.obj₀Equiv.symm 0) ((pullback.fst bd vv).app _ y) = v ∧
        D.ev (stdSimplex.obj₀Equiv.symm 1) ((pullback.fst bd vv).app _ y) = v' := by
    have hy := pullback_cond_app bd vv y
    rw [bd_app, vv_app] at hy
    exact ⟨congrArg Prod.fst hy, congrArg Prod.snd hy⟩
  -- Any two of them agree.
  have all_eq (y y' : (pullback bd vv) _⦋0⦌) : y = y' := by
    refine pullback_ext' (D.ext₀ t.sep fun l => ?_) ((eq_pt _).trans (eq_pt _).symm)
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective l
    fin_cases j
    · exact (ends_eq y).1.trans (ends_eq y').1.symm
    · exact (ends_eq y).2.trans (ends_eq y').2.symm
  -- The relation between `v` and `v'` provides one.
  let a := edgeMap t (hv v')
  have ha₀ : D.ev (stdSimplex.obj₀Equiv.symm 0) (D.vert a) = v := by
    rw [D.ev_vert, edgeMap_zero]
  have ha₁ : D.ev (stdSimplex.obj₀Equiv.symm 1) (D.vert a) = v' := by
    rw [D.ev_vert, edgeMap_one]
  let y₀ : (pullback bd vv) _⦋0⦌ := pullbackVertex (D.vert a) pt (by
    rw [bd_app, vv_app, ha₀, ha₁])
  -- A thin simplicial set with exactly one vertex is terminal.
  have tp : Thin (pullback bd vv) :=
    thinPullback _ _ (D.thin t) thinPoint (sep_tensor t.sep t.sep)
  have ht : IsTerminal (pullback bd vv) := IsTerminal.ofUniqueHom
    (fun B => tp.lift (fun _ => y₀) fun _ => tp.refl _)
    fun B m => tp.sep _ _ fun b => all_eq _ _
  have : IsIso (toUnit (pullback bd vv)) :=
    ⟨⟨ht.from _, ht.hom_ext _ _,
      CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _⟩⟩
  refine MorphismProperty.rlp_of_isIso _ _

theorem ExpData.ev_symm_app {P L S B : SSet.{u}} (D : ExpData P L S) (p : L ⊗ B ⟶ S)
    (l : L _⦋0⦌) (b : B _⦋0⦌) :
    D.ev l ((D.Φ.symm p).app _ b) = p.app _ (pair l b) := by
  rw [← D.Φ_app, Equiv.apply_symm_apply]

theorem expIhom_ev_map {L S S' : SSet.{u}} (p : S ⟶ S') (l : L _⦋0⦌)
    (z : ((ihom L).obj S) _⦋0⦌) :
    (expIhom L S').ev l (((ihom L).map p).app _ z) =
      p.app _ ((expIhom L S).ev l z) := by
  rw [expIhom_ev, expIhom_ev]
  have hp := NatTrans.congr_app (ihom.ev_naturality L p) (op ⦋0⦌)
  exact ConcreteCategory.congr_hom hp (pair (B := (ihom L).obj S) l z)

theorem evS_evVertex (S : SSet.{u}) (j : Fin 2) (z : (sHom Δ[1] S) _⦋0⦌) :
    (expSHom Δ[0] S).ev pt ((S.evVertex j).app _ z) =
      (expSHom Δ[1] S).ev (stdSimplex.obj₀Equiv.symm j) z := by
  calc (expSHom Δ[0] S).ev pt ((S.evVertex j).app _ z)
      = (expSHom Δ[1] S).ev
          ((const (stdSimplex.obj₀Equiv.symm j) : Δ[0] ⟶ Δ[1]).app _ pt) z := rfl
    _ = _ := by rw [const_app_zero]

theorem evS_toE (S : SSet.{u}) (v : S _⦋0⦌) :
    (expSHom Δ[0] S).ev pt (S.toEHomStdSimplexZero.app _ v) = v := by
  obtain ⟨r, hr⟩ : ∃ r : op ⦋0⦌ ⟶ op ⦋0⦌,
      (expSHom Δ[0] S).ev pt (S.toEHomStdSimplexZero.app _ v) = S.map r v := ⟨_, rfl⟩
  have hr' : r = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [hr, hr', Functor.map_id_apply]

section Cocone

variable {L S : SSet.{u}} (p : L ⟶ S)

theorem cocone_leg (z : (coconeSpace p) _⦋0⦌) (l : L _⦋0⦌) :
    (expSHom Δ[1] S).ev (stdSimplex.obj₀Equiv.symm 0) ((expIhom L _).ev l (coconeLegs z)) =
        p.app _ l ∧
      (expSHom Δ[1] S).ev (stdSimplex.obj₀Equiv.symm 1) ((expIhom L _).ev l (coconeLegs z)) =
        coconeApex z := by
  have hz := pullback_cond_app _ _ z
  refine ⟨?_, ?_⟩
  · have hd : diagramVertex (p ≫ S.toEHomStdSimplexZero) =
        (expIhom L (sHom Δ[0] S)).vert (p ≫ S.toEHomStdSimplexZero) := rfl
    have h₀ : ((ihom L).map (S.evVertex 0)).app _ (coconeLegs z) =
        (const (diagramVertex (p ≫ S.toEHomStdSimplexZero))).app _
          (coconeApex z) :=
      congrArg Prod.fst hz
    have h₀' := congrArg (fun y => (expSHom Δ[0] S).ev pt ((expIhom L _).ev l y)) h₀
    dsimp only at h₀'
    rw [expIhom_ev_map, evS_evVertex] at h₀'
    rw [const_app_zero, hd, ExpData.ev_vert, comp_app_apply, evS_toE] at h₀'
    exact h₀'
  · have h₁ : ((ihom L).map (S.evVertex 1)).app _ (coconeLegs z) =
        ((expIhom L (sHom Δ[0] S)).Φ.symm
          (snd L S ≫ S.toEHomStdSimplexZero)).app _ (coconeApex z) :=
      congrArg Prod.snd hz
    have h₁' := congrArg (fun y => (expSHom Δ[0] S).ev pt ((expIhom L _).ev l y)) h₁
    dsimp only at h₁'
    rw [expIhom_ev_map, evS_evVertex, ExpData.ev_symm_app, comp_app_apply] at h₁'
    exact h₁'.trans (evS_toE S _)

/-- The space of cocones under a diagram in a thin simplicial set is thin. -/
def thinCocone (t : Thin S) : Thin (coconeSpace p) :=
  thinPullback _ _
    ((expIhom L _).thin ((expSHom Δ[1] S).thin t)) t
    (sep_tensor
      ((expIhom L _).thin ((expSHom Δ[0] S).thin t)).sep
      ((expIhom L _).thin ((expSHom Δ[0] S).thin t)).sep)

/-- Cocones in a thin simplicial set are related whenever their apexes are. -/
theorem thinCocone_rel (t : Thin S) (z z' : (coconeSpace p) _⦋0⦌)
    (hz : t.R (coconeApex z) (coconeApex z')) : (thinCocone p t).R z z' := by
  refine ⟨fun l b => ?_, hz⟩
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
  change t.R
    ((expSHom Δ[1] S).ev _ ((expIhom L _).ev l (coconeLegs z)))
    ((expSHom Δ[1] S).ev _ ((expIhom L _).ev l (coconeLegs z')))
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · rw [(cocone_leg p z l).1, (cocone_leg p z' l).1]
    exact t.refl _
  · rw [(cocone_leg p z l).2, (cocone_leg p z' l).2]
    exact hz

/-- A cocone in a thin simplicial set is a colimit if its apex is related to the apexes of all
cocones. -/
theorem isColimitCocone_of_thin (t : Thin S) (z : (coconeSpace p) _⦋0⦌)
    (hz : ∀ z' : (coconeSpace p) _⦋0⦌, t.R (coconeApex z) (coconeApex z')) :
    IsColimitCocone z := by
  refine isHomInitial_of_thin (thinCocone p t) z ?_
  intro z'
  exact thinCocone_rel p t z z' (hz z')

/-- The edges `p l ⟶ v` assembled into one map, giving the legs of a cocone with apex `v`. -/
def legsMap (t : Thin S) (v : S _⦋0⦌) (hv : ∀ l : L _⦋0⦌, t.R (p.app _ l) v) :
    L ⟶ sHom Δ[1] S :=
  ((expSHom Δ[1] S).thin t).lift
    (fun l => (expSHom Δ[1] S).vert (edgeMap t (hv l)))
    fun w b => by
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
      obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · rw [ExpData.ev_vert, ExpData.ev_vert, edgeMap_zero, edgeMap_zero]
        exact t.rel_app p w
      · rw [ExpData.ev_vert, ExpData.ev_vert, edgeMap_one, edgeMap_one]
        exact t.refl v

theorem legsMap_ev (t : Thin S) (v : S _⦋0⦌) (hv : ∀ l : L _⦋0⦌, t.R (p.app _ l) v)
    (l : L _⦋0⦌) (j : Fin 2) :
    (expSHom Δ[1] S).ev (stdSimplex.obj₀Equiv.symm j)
      ((expIhom L _).ev l ((expIhom L _).vert (legsMap p t v hv))) =
        if j = 0 then p.app _ l else v := by
  rw [ExpData.ev_vert, legsMap]
  erw [Thin.lift_app]
  rw [ExpData.ev_vert]
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · rw [edgeMap_zero]
    rfl
  · rw [edgeMap_one]
    rfl

theorem mkCocone_cond (t : Thin S) (v : S _⦋0⦌)
    (hv : ∀ l : L _⦋0⦌, t.R (p.app _ l) v) :
    (lift ((ihom L).map (S.evVertex 0)) ((ihom L).map (S.evVertex 1))).app _
        ((expIhom L _).vert (legsMap p t v hv)) =
      (lift (const (diagramVertex (p ≫ S.toEHomStdSimplexZero)))
        (curry (snd L S ≫ S.toEHomStdSimplexZero))).app _ v := by
  have hd : diagramVertex (p ≫ S.toEHomStdSimplexZero) =
      (expIhom L (sHom Δ[0] S)).vert (p ≫ S.toEHomStdSimplexZero) := rfl
  refine Prod.ext ?_ ?_
  · change ((ihom L).map (S.evVertex 0)).app _
        ((expIhom L _).vert (legsMap p t v hv)) =
      (const (diagramVertex (p ≫ S.toEHomStdSimplexZero))).app _ v
    refine (expIhom L _).ext₀ ((expSHom Δ[0] S).thin t).sep fun l => ?_
    refine (expSHom Δ[0] S).ext₀ t.sep fun b => ?_
    rw [eq_pt b, expIhom_ev_map, evS_evVertex, legsMap_ev]
    rw [const_app_zero, hd, ExpData.ev_vert, comp_app_apply, evS_toE]
    rfl
  · change ((ihom L).map (S.evVertex 1)).app _
        ((expIhom L _).vert (legsMap p t v hv)) =
      ((expIhom L (sHom Δ[0] S)).Φ.symm
        (snd L S ≫ S.toEHomStdSimplexZero)).app _ v
    refine (expIhom L _).ext₀ ((expSHom Δ[0] S).thin t).sep fun l => ?_
    refine (expSHom Δ[0] S).ext₀ t.sep fun b => ?_
    rw [eq_pt b, expIhom_ev_map, evS_evVertex, legsMap_ev]
    rw [ExpData.ev_symm_app, comp_app_apply, evS_toE]
    rfl

/-- The cocone under `p` with apex `v`, where `v` is a vertex of a thin simplicial set to which
every `p l` is related. -/
def mkCocone (t : Thin S) (v : S _⦋0⦌) (hv : ∀ l : L _⦋0⦌, t.R (p.app _ l) v) :
    (coconeSpace p) _⦋0⦌ :=
  pullbackVertex ((expIhom L _).vert (legsMap p t v hv)) v
    (mkCocone_cond p t v hv)

theorem coconeApex_mkCocone (t : Thin S) (v : S _⦋0⦌)
    (hv : ∀ l : L _⦋0⦌, t.R (p.app _ l) v) : coconeApex (mkCocone p t v hv) = v :=
  pullbackVertex_snd _ _ _

end Cocone

theorem vtx_yonedaEquiv {S : SSet.{u}} {d : ℕ} (p : Δ[d] ⟶ S) (j : Fin (d + 1)) :
    vtx (yonedaEquiv p) j = p.app _ (stdSimplex.obj₀Equiv.symm j) := by
  rw [← yonedaEquiv_symm_app_vtx, Equiv.symm_apply_apply]

/-- The source `δ 1` of an edge is its vertex number `0`. -/
theorem δ_one_eq_vtx {S : SSet.{u}} (w : S _⦋1⦌) : S.δ 1 w = vtx w 0 := by
  change S.map (SimplexCategory.δ 1).op w = vtx w 0
  rw [SimplexCategory.δ_one_eq_const]
  rfl

/-- The target `δ 0` of an edge is its vertex number `1`. -/
theorem δ_zero_eq_vtx {S : SSet.{u}} (w : S _⦋1⦌) : S.δ 0 w = vtx w 1 := by
  change S.map (SimplexCategory.δ 0).op w = vtx w 1
  rw [SimplexCategory.δ_zero_eq_const]
  rfl

/-- The vertices of a diagram in a thin simplicial set are related to the apex of any
cocone under it. -/
theorem rel_coconeApex {L S : SSet.{u}} {p : L ⟶ S} (t : Thin S)
    (z : (coconeSpace p) _⦋0⦌) (l : L _⦋0⦌) :
    t.R (p.app _ l) (coconeApex z) := by
  obtain ⟨h₀, h₁⟩ := cocone_leg p z l
  have hl := ExpData.rel_ev (expSHom Δ[1] S) t ((expIhom L _).ev l (coconeLegs z))
    (yonedaEquiv (𝟙 Δ[1]))
  rw [vtx_yonedaEquiv, vtx_yonedaEquiv] at hl
  erw [h₀, h₁] at hl
  exact hl

/-- The edge `z ⟶ z'` between cocones in a thin simplicial set which comes from a relation between
their apexes. -/
def coconeEdge {L S : SSet.{u}} {p : L ⟶ S} (t : Thin S)
    (z z' : (coconeSpace p) _⦋0⦌) (hz : t.R (coconeApex z) (coconeApex z')) :
    (coconeSpace p) _⦋1⦌ :=
  yonedaEquiv
    (edgeMap (thinCocone p t) (thinCocone_rel p t z z' hz))

theorem coconeEdge_src {L S : SSet.{u}} {p : L ⟶ S} (t : Thin S)
    (z z' : (coconeSpace p) _⦋0⦌) (hz : t.R (coconeApex z) (coconeApex z')) :
    (coconeSpace p).δ 1 (coconeEdge t z z' hz) = z :=
  (δ_one_eq_vtx _).trans (by rw [coconeEdge, vtx_yonedaEquiv, edgeMap_zero])

theorem coconeEdge_tgt {L S : SSet.{u}} {p : L ⟶ S} (t : Thin S)
    (z z' : (coconeSpace p) _⦋0⦌) (hz : t.R (coconeApex z) (coconeApex z')) :
    (coconeSpace p).δ 0 (coconeEdge t z z' hz) = z' :=
  (δ_zero_eq_vtx _).trans (by rw [coconeEdge, vtx_yonedaEquiv, edgeMap_one])

namespace Model

/-- The nerve `C = N(ℕ∞)`, a symmetric monoidal ∞-category under multiplication, with unit `1`. -/
abbrev C : SSet.{0} := nerve ℕ∞

/-- Thinness of `C`, as the nerve of a poset. -/
abbrev TC : Thin C := thinNerve ℕ∞

/-- The vertex of `C` given by the element `m` of `ℕ∞`. -/
def ofVal (m : ℕ∞) : C _⦋0⦌ :=
  nerveEquiv.symm m

theorem val_ofVal (m : ℕ∞) : nerveEquiv (ofVal m) = m :=
  nerveEquiv.apply_symm_apply m

/-- The nerve of `Σ_d` as a groupoid with one object:
`P(d) = Mul_{Comm}(X, …, X; Y)_{hΣ_d} ≃ BΣ_d`. -/
abbrev P (d : ℕ) : SSet.{0} :=
  nerve (SingleObj (Equiv.Perm (Fin d)))

/-- The vertex of `BΣ_d` given by the only object of `Σ_d`. -/
def star (d : ℕ) : (P d) _⦋0⦌ :=
  nerveEquiv.symm (SingleObj.star _)

/-- The diagram `h̄₁ : P(d) → C` given by `C^{⊗d} = 2ᵈ` and the action of `Σ_d` on it, which is
trivial since `C` is a poset. -/
def hbar (d : ℕ) : P d ⟶ C :=
  const (ofVal (2 ^ d))

theorem rel_hbar {d : ℕ} {m : ℕ∞} (hm : 2 ^ d ≤ m) (b : (P d) _⦋0⦌) :
    TC.R ((hbar d).app _ b) (ofVal m) := by
  change nerveEquiv ((const (ofVal (2 ^ d)) : P d ⟶ C).app _ b) ≤
    nerveEquiv (ofVal m)
  rwa [const_app_zero, val_ofVal, val_ofVal]

/-- The free commutative algebra on `2` has underlying object `A = ∐ Symᵈ(2) = ⨆ 2ᵈ`, which
is `⊤`. -/
theorem iSup_two_pow : ⨆ d : ℕ, (2 : ℕ∞) ^ d = ⊤ := by
  rw [iSup_eq_top]
  intro m hm
  obtain ⟨d, rfl⟩ := ENat.ne_top_iff_exists.mp hm.ne
  refine ⟨d, ?_⟩
  exact_mod_cast Nat.lt_two_pow_self

/-- The cocone `h̄₁ ⇒ A(Y)` whose apex is the free algebra, `A = ⨆ᵢ 2ⁱ = ⊤`. -/
def freeCocone (d : ℕ) : (coconeSpace (hbar d)) _⦋0⦌ :=
  mkCocone (hbar d) TC (ofVal (⨆ i : ℕ, (2 : ℕ∞) ^ i))
    (rel_hbar (le_iSup _ d))

/-- The cocone under `h̄₁` whose apex is the symmetric power `Symᵈ(2) = 2ᵈ`. -/
def symCocone (d : ℕ) : (coconeSpace (hbar d)) _⦋0⦌ :=
  mkCocone (hbar d) TC (ofVal (2 ^ d))
    (rel_hbar le_rfl)

theorem isColimit_symCocone (d : ℕ) : IsColimitCocone (symCocone d) := by
  refine isColimitCocone_of_thin (hbar d) TC (symCocone d) fun z => ?_
  have hl := rel_coconeApex TC z (star d)
  change nerveEquiv ((const (ofVal (2 ^ d)) : P d ⟶ C).app _ (star d)) ≤ _ at hl
  rw [const_app_zero] at hl
  unfold symCocone
  rw [coconeApex_mkCocone]
  exact hl

/-- The map `Symᵈ(2) = 2ᵈ → A = ⊤` comparing the colimit with the free algebra. -/
def comparison (d : ℕ) :
    ColimitComparison (hbar d) (freeCocone d) where
  colim := symCocone d
  isColimit := isColimit_symCocone d
  edge := coconeEdge TC (symCocone d) (freeCocone d) (by
    change nerveEquiv (coconeApex (symCocone d)) ≤
      nerveEquiv (coconeApex (freeCocone d))
    rw [symCocone, coconeApex_mkCocone, freeCocone, coconeApex_mkCocone, val_ofVal, val_ofVal]
    exact le_iSup _ d)
  src := coconeEdge_src _ _ _ _
  tgt := coconeEdge_tgt _ _ _ _

end Model

/-- The comparison map from `Sym²_{Comm}(2) = 2 · 2` to the free commutative algebra
`A = ∐ₙ Symⁿ(2) = ⨆ₙ 2ⁿ = ⊤` generated by `2`, where the ambient symmetric monoidal ∞-category over
`Comm` is the poset `(ℕ∞, ≤, ·, 1)`. Here `P(2) = BΣ₂` and `h̄₁` is the constant diagram at
`C^{⊗2} = 4`; the data are a colimit cocone with apex `4` together with an edge of cocones from it
to the cocone with apex `⊤` (HA Remark 3.1.3.11, Proposition 3.1.3.13 at `κ = ℵ₁`, `O = Comm`,
`Y = X = ⟨1⟩`, `n = 2`). -/
def comparisonSymTwo :
    ColimitComparison (Model.hbar 2)
      (Model.freeCocone 2) :=
  Model.comparison 2

/-- The comparison map starts at `4 = 2 · 2 = Sym²(2)`. -/
theorem apex_colim_comparisonSymTwo : nerveEquiv
    (coconeApex comparisonSymTwo.colim) = 4 := by
  change nerveEquiv (coconeApex (Model.symCocone 2)) = 4
  unfold Model.symCocone
  rw [coconeApex_mkCocone]
  exact (Model.val_ofVal _).trans (by norm_num)

/-- The comparison map ends at the free algebra `A = ⨆ₙ 2ⁿ`, which is `⊤` and so differs
from `4`. -/
theorem apex_free_comparisonSymTwo :
    nerveEquiv (coconeApex (Model.freeCocone 2)) = ⊤ := by
  unfold Model.freeCocone
  rw [coconeApex_mkCocone]
  exact (Model.val_ofVal _).trans Model.iSup_two_pow

end Cartesian

end QT.Witnesses.AlgebraicTopology.Quasicategory.Operad

