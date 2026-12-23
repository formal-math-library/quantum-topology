/-
The values at the vertices in two frames.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Contraction.Corners
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Contraction.Frame
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Contraction.Renumbering

/-!
# The vertices in two frames

The germs at a vertex of one frame, relisted along another, have there the same value.

## Main definitions

* `Geometry.SimplicialComplex.frameTransfer`: a germ vector of one frame in another.

## Main results

* `Geometry.SimplicialComplex.nodeValue_frameTransfer`
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.Shadow Set

noncomputable section

namespace Geometry.SimplicialComplex

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] {k : Type w} [Field k] [Linear k C]
  {ι : Type*} {V : ι → C} {r : ι → k} {θ : 𝟭 C ≅ 𝟭 C}

/-- Relisting through names of the points. -/
theorem relist_names {E α : Type*} [DecidableEq E] [DecidableEq α] {φ : α → E}
    (hφ : Function.Injective φ) (leg : E → ι × Bool) {p q : Fin 3 → E} {a b : Fin 3 → α}
    (hp : p = φ ∘ a) (hq : q = φ ∘ b)
    (f : multiplicitySpace V (leg (p 0)) (leg (p 1)) (leg (p 2))) :
    relist k V r leg p q f = recast V (relist k V r (leg ∘ φ) a b (recast V f)) := by
  subst hp hq
  rw [relist_map hφ]
  erw [recast_self, recast_self]

/-- The tetrahedral graph with legs named by their two nodes. -/
theorem normalisedSixJ_eq_quadForm {lg : Fin 4 → Fin 3 → ι × Bool} {L : Fin 4 → Fin 4 → ι × Bool}
    (e : ∀ p i, lg p i = L p (planarTarget p i))
    (v : ∀ p, multiplicitySpace V (lg p 0) (lg p 1) (lg p 2)) :
    normalisedSixJ k θ V (a := lg 0 0) (b := lg 0 1) (c := lg 0 2) (d := lg 1 1) (e := lg 1 2)
        (f := lg 2 1) (v 0) (recast V (v 1)) (recast V (v 2)) (recast V (v 3)) =
      quadForm θ L fun p => recast V (v p) := by
  obtain rfl : lg = fun p i => L p (planarTarget p i) := funext fun p => funext (e p)
  simp only [recast_self]
  rfl

/-- The position of the node `q` in the listing at the node `p`. -/
def targetIndex : Fin 4 → Fin 4 → Fin 3 :=
  ![![0, 2, 0, 1], ![0, 0, 2, 1], ![2, 0, 0, 1], ![2, 1, 0, 0]]

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}
  (ε : T.RegionOrientation) (F G : T.GermFrame) (col : Finset E → ι)

variable (V r) in
/-- The vector of a germ in the frame `F`, listed as `G` lists that germ. -/
def frameTransfer (vec : ∀ w x, germSpace V ε F col w x) (w x : E) : germSpace V ε G col w x :=
  relist k V r (germLeg ε col w x) (F.side w x) (G.side w x) (vec w x)

variable {ε F G col} [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
  (hθ : IsRibbon θ) (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i)) (hr : ∀ i, r i ≠ 0)
  (hcol : ∀ u s t, T.SameCorner u s t → col s = col t)

include hθ h hr hcol

omit [IsFusion k C] in
theorem pairValueOf_frameTransfer (vec : ∀ w x, germSpace V ε F col w x) {w : E}
    (hw : (T.branches w).ncard = 2) :
    pairValueOf k θ V ε G col (frameTransfer V r ε F G col vec) w =
      pairValueOf k θ V ε F col vec w := by
  have hs : ∀ i, T.IsSingularEdge w (F.pairNumbering w i) := fun i =>
    (F.pair_spec w hw).1.subset ⟨i, rfl⟩
  have hG : ∀ i, ∃ p, F.pairNumbering w p = G.pairNumbering w i := fun i =>
    (F.pair_spec w hw).1.symm.subset ((G.pair_spec w hw).1.subset ⟨i, rfl⟩)
  obtain ⟨p, hp⟩ := hG 0
  obtain ⟨q, hq⟩ := hG 1
  have hpq : p ≠ q := fun e => (injective_of_range_ncard _ (G.pair_spec w hw).1 hw).ne
    (by decide : (0 : Fin 2) ≠ 1) (by rw [← hp, ← hq, e])
  choose π hπ using F.side_mem G (hs p)
  have hπi : Function.Injective π := fun i j e => (G.side_spec w _ (hs p)).1 (by
    rw [← hπ i, ← hπ j, e])
  have hrev : ∀ j, G.side w (F.pairNumbering w q) j =
      F.side w (F.pairNumbering w q) (π j.rev).rev := by
    intro j
    have e := F.side_pair G hw hp.symm hq.symm (i := π j.rev) (j := j.rev) (by rw [hπ, hp])
    rw [← hq, Fin.rev_rev] at e
    exact e.symm
  have key : ∀ {a b}, G.pairNumbering w 0 = a → G.pairNumbering w 1 = b →
      pairValueOf k θ V ε G col (frameTransfer V r ε F G col vec) w =
        multiplicityPairing k θ V (frameTransfer V r ε F G col vec w a)
          (recast V (frameTransfer V r ε F G col vec w b)) := by
    rintro a b rfl rfl
    rfl
  have hl : ∀ i : Fin 3, germLeg ε col w (F.pairNumbering w q)
      (F.side w (F.pairNumbering w q) i.rev) =
        negLeg (germLeg ε col w (F.pairNumbering w p) (F.side w (F.pairNumbering w p) i)) := by
    intro i
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :=
      (by decide : ∀ p q : Fin 2, p ≠ q → (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)) p q hpq
    · exact germLeg_pairNumbering ε F hcol hw i
    · have e := germLeg_pairNumbering ε F hcol hw i.rev
      rw [Fin.rev_rev] at e
      rw [e]
      simp [negLeg]
  rw [key hp.symm hq.symm]
  simp only [frameTransfer]
  rw [multiplicityPairing_renumber hθ h hr (π := π) (F.side_spec w _ (hs p)).1
    (F.side_spec w _ (hs q)).1 hπi (funext fun j => (hπ j).symm) (funext fun j => hrev j) hl]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :=
    (by decide : ∀ p q : Fin 2, p ≠ q → (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)) p q hpq
  · rfl
  · exact (multiplicityPairing_recast_symm hθ (hl 2) (hl 1) (hl 0) _ _).symm

theorem quadValueOf_frameTransfer (vec : ∀ w x, germSpace V ε F col w x) {w : E}
    (hw : (T.branches w).ncard = 4) :
    quadValueOf k θ V ε G col (frameTransfer V r ε F G col vec) w =
      quadValueOf k θ V ε F col vec w := by
  have hs : ∀ i, T.IsSingularEdge w (F.quadNumbering w i) := fun i =>
    (F.quad_spec w hw).1.subset ⟨i, rfl⟩
  choose σ hσ using fun i => (F.quad_spec w hw).1.symm.subset ((G.quad_spec w hw).1.subset ⟨i, rfl⟩)
  have hσi : Function.Injective σ := fun i j e =>
    injective_of_range_ncard _ (G.quad_spec w hw).1 hw (by rw [← hσ i, ← hσ j, e])
  have hinv : ∀ p i, planarTarget p i ≠ p ∧ targetIndex p (planarTarget p i) = i := by decide
  have hinv' : ∀ p q, q ≠ p → planarTarget p (targetIndex p q) = q := by decide
  have hback : ∀ p q, q ≠ p → planarTarget q (targetIndex q p) = p :=
    fun p q hpq => hinv' q p hpq.symm
  let ψ : Fin 4 → Fin 4 → E := fun p q =>
    if q = p then w else F.side w (F.quadNumbering w p) (targetIndex p q)
  let L : Fin 4 → Fin 4 → ι × Bool := fun p q => germLeg ε col w (F.quadNumbering w p) (ψ p q)
  have hψt : ∀ p i, ψ p (planarTarget p i) = F.side w (F.quadNumbering w p) i := fun p i => by
    simp only [ψ, if_neg (hinv p i).1, (hinv p i).2]
  have hψ : ∀ p, Function.Injective (ψ p) := by
    intro p a b e
    have hw' : ∀ i, F.side w (F.quadNumbering w p) i ≠ w := fun i e =>
      (isOrderedFace_triple.1 (F.isOrderedFace_side (hs p) i)).2.1 e.symm
    simp only [ψ] at e
    split_ifs at e with ha hb hb
    · rw [ha, hb]
    · exact absurd e.symm (hw' _)
    · exact absurd e (hw' _)
    · rw [← hinv' p a ha, ← hinv' p b hb, (F.side_spec w _ (hs p)).1 e]
  have hL : ∀ p q, p ≠ q → L q p = negLeg (L p q) := by
    intro p q hpq
    simp only [L, ψ, if_neg hpq, if_neg hpq.symm]
    exact germLeg_quadNumbering ε F hcol hw (hinv' p q hpq.symm) (hinv' q p hpq)
  have hσside : ∀ p j, G.side w (G.quadNumbering w p) j = ψ (σ p) (σ (planarTarget p j)) := by
    intro p j
    rw [F.side_quad G hw (fun p => (hσ p).symm) p (i := targetIndex (σ p) (σ (planarTarget p j)))
      (hinv' _ _ (hσi.ne (hinv p j).1))]
    simp only [ψ, if_neg (hσi.ne (hinv p j).1)]
  have eF : quadValueOf k θ V ε F col vec w =
      quadForm θ L fun p => recast V (vec w (F.quadNumbering w p)) :=
    normalisedSixJ_eq_quadForm (lg := fun p i =>
      germLeg ε col w (F.quadNumbering w p) (F.side w (F.quadNumbering w p) i))
      (fun p i => by simp only [L, hψt]) fun p => vec w (F.quadNumbering w p)
  have eG : quadValueOf k θ V ε G col (frameTransfer V r ε F G col vec) w =
      quadForm θ (fun p q => L (σ p) (σ q))
        fun p => recast V (frameTransfer V r ε F G col vec w (G.quadNumbering w p)) :=
    normalisedSixJ_eq_quadForm (lg := fun p i =>
      germLeg ε col w (G.quadNumbering w p) (G.side w (G.quadNumbering w p) i))
      (fun p i => by simp only [L, hσside, hσ]) fun p =>
        frameTransfer V r ε F G col vec w (G.quadNumbering w p)
  rw [eF, eG, ← quadForm_renumber hθ h hr σ hσi L hL fun p => recast V (vec w (F.quadNumbering w p))]
  refine congrArg (quadForm θ _) (funext fun p => ?_)
  have move : ∀ {a b : E}, a = b → ∀ {x y z : ι × Bool},
      (recast V (frameTransfer V r ε F G col vec w a) : multiplicitySpace V x y z) =
        recast V (frameTransfer V r ε F G col vec w b) := by
    rintro a b rfl x y z
    rfl
  rw [move (hσ p).symm, frameTransfer, relist_names (hψ (σ p)) _
    (a := planarTarget (σ p)) (b := σ ∘ planarTarget p) (funext fun i => (hψt _ i).symm)
    (funext fun j => by simp only [Function.comp_apply]; rw [← hσside, hσ])]
  rw [recast_recast (by simp only [Function.comp_apply, ← hσside, hσ])
    (by simp only [Function.comp_apply, ← hσside, hσ])
    (by simp only [Function.comp_apply, ← hσside, hσ])]
  exact recast_self V _

/-- **The germs relisted along another frame keep the value of every vertex.** -/
theorem nodeValue_frameTransfer (vec : ∀ w x, germSpace V ε F col w x) :
    ∀ n, nodeValue k θ V ε G col (frameTransfer V r ε F G col vec) n =
      nodeValue k θ V ε F col vec n
  | .inl w => pairValueOf_frameTransfer hθ h hr hcol vec w.2
  | .inr w => quadValueOf_frameTransfer hθ h hr hcol vec w.2

end Geometry.SimplicialComplex

end
