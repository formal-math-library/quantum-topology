import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.Consecutive
import Canon.Other.Proofs.Lemmas.Skein.Reduced.CornerArc

/-!
# Removing a sign `-` with a corner arc

Let the highest end on the edge after a marked point have sign `-`. Below the corner arc there
with both signs `+` the tangle is a multiple of a tangle with fewer signs `-`, as the bad arcs
vanish in the reduced algebra.

## Main results

* `Canon.Skein.IsCornerChart.exists_mk_cornerArc_mul`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

namespace StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

open scoped Classical in
/-- The number of ends with sign `-`. -/
def minusCount (α : StatedTangle F) : ℕ :=
  (Finset.univ.filter fun p : α.End => α.state p = -1).card

lemma minusCount_eq_zero_iff {α : StatedTangle F} : α.minusCount = 0 ↔ α.IsPlus := by
  classical
  simp only [minusCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    forall_true_left, IsPlus]
  exact forall_congr' fun p => ⟨fun h => (Int.units_eq_one_or _).resolve_right h,
    fun h => by rw [h]; decide⟩

/-- The signs `-` of a product are those of the factors. -/
lemma minusCount_stack (α β : StatedTangle F) :
    (α.stack β).minusCount = α.minusCount + β.minusCount := by
  classical
  simp only [minusCount, Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right]

/-- Turning a sign `-` into `+` lowers the number of signs `-` by one. -/
lemma minusCount_update (α : StatedTangle F) {x : α.End} (hx : α.state x = -1) :
    (⟨α.toTangle, update α.state x 1⟩ : StatedTangle F).minusCount + 1 = α.minusCount := by
  classical
  simp only [minusCount, Finset.card_filter]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x),
    ← Finset.sum_erase_add (a := x) _ (fun r => if α.state r = -1 then 1 else 0)
      (Finset.mem_univ x), update_self, hx, if_pos rfl, if_neg (by decide), add_zero]
  refine congrArg (· + 1) (Finset.sum_congr rfl fun r hr => ?_)
  rw [update_of_ne (Finset.ne_of_mem_erase hr)]

/-- Exchanging the signs of an end of the lower and an end of the upper factor of a product
changes the signs of the factors. -/
lemma stack_state_comp_swap (α β : StatedTangle F) (x : α.End) (z : β.End) :
    (⟨(α.stack β).toTangle, (α.stack β).state ∘
        Equiv.swap (Fin.natAdd α.numArcs z.1, z.2) (Fin.castAdd β.numArcs x.1, x.2)⟩ :
      StatedTangle F) =
    StatedTangle.stack ⟨α.toTangle, update α.state x (β.state z)⟩
      ⟨β.toTangle, update β.state z (α.state x)⟩ := by
  refine congrArg (StatedTangle.mk (α.stack β).toTangle) (funext fun ⟨i, d⟩ => ?_)
  have hne : ∀ (i : Fin α.numArcs) (j : Fin β.numArcs) (d d' : Bool),
      (Fin.castAdd β.numArcs i, d) ≠ (Fin.natAdd α.numArcs j, d') := fun i j d d' h => by
    have h' := congrArg Fin.val (congrArg Prod.fst h)
    simp at h'
    omega
  induction i using Fin.addCases with
  | left i =>
    simp only [comp_apply, Fin.append_left]
    rcases eq_or_ne (i, d) x with rfl | e
    · rw [Equiv.swap_apply_right, update_self]
      simp only [Fin.append_right]
    · have h' : (Fin.castAdd β.numArcs i, d) ≠ (Fin.castAdd β.numArcs x.1, x.2) := fun h =>
        e (Prod.ext (Fin.castAdd_injective _ _ (congrArg Prod.fst h)) (Prod.mk.inj h).2)
      rw [update_of_ne e, Equiv.swap_apply_of_ne_of_ne (hne i z.1 d z.2) h']
      simp only [Fin.append_left]
  | right j =>
    simp only [comp_apply, Fin.append_right]
    rcases eq_or_ne (j, d) z with rfl | e
    · rw [Equiv.swap_apply_left, update_self]
      simp only [Fin.append_left]
    · have h' : (Fin.natAdd α.numArcs j, d) ≠ (Fin.natAdd α.numArcs z.1, z.2) := fun h =>
        e (Prod.ext (Fin.natAdd_injective _ _ (congrArg Prod.fst h)) (Prod.mk.inj h).2)
      rw [update_of_ne e, Equiv.swap_apply_of_ne_of_ne h' (hne x.1 j x.2 d).symm]
      simp only [Fin.append_right]

variable [T2Space F] (o : ManifoldOrientation (𝓡∂ 2) F) {R : Type*} [CommRing R] (u : Rˣ)

/-- Two consecutive ends, the higher `-` and the lower `+`: the tangle without them has one sign
`-` fewer. -/
lemma exists_mk_swap_minusCount (α : StatedTangle F) (p q : α.End) (hpq : α.toTangle.IsAbove p q)
    (hp : α.state p = 1) (hq : α.state q = -1)
    (hgap : ∀ r, α.toTangle.IsAbove p r → ¬α.toTangle.IsAbove r q) :
    ∃ β : StatedTangle F, β.minusCount + 1 = α.minusCount ∧
      StatedSkeinAlgebra.mk o u α =
        (u : R) ^ 4 • StatedSkeinAlgebra.mk o u ⟨α.toTangle, α.state ∘ Equiv.swap p q⟩ +
          (↑u⁻¹ : R) • StatedSkeinAlgebra.mk o u β := by
  classical
  obtain ⟨β, g, hg, hgz, hn, hmk⟩ :=
    StatedSkeinAlgebra.exists_mk_swap_of_consecutive o u α p q hpq hp hq hgap
  have hne : p ≠ q := fun e => lt_irrefl _ (e ▸ hpq.2)
  have him : Finset.univ.image g = {p, q}ᶜ := by
    refine Finset.eq_of_subset_of_card_le (fun r hr => ?_) ?_
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hr
      simp [(hgz z).1, (hgz z).2.1]
    · rw [Finset.card_compl, Finset.card_image_of_injective _ hg, Finset.card_pair hne]
      simp only [Tangle.End, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool]
      omega
  refine ⟨β, ?_, hmk⟩
  rw [minusCount, minusCount, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_compl_add_sum ({p, q} : Finset α.End), ← him,
    Finset.sum_image fun x _ y _ e => hg e, Finset.sum_pair hne, hp, hq]
  simp only [(hgz _).2.2.2, if_true, if_neg (by decide : (1 : ℤˣ) ≠ -1), zero_add]

end StatedTangle

namespace IsCornerChart

variable {S : MarkedSurface} {p : S.carrier} {ψ : EuclideanHalfSpace 2 → S.carrier}
  (hψ : IsCornerChart S p ψ) {R : Type*} [CommRing R] {u : Rˣ}

/-- The end of the corner arc after the marked point is the lower one. -/
lemma height_cornerArc (ε ε' : ℤˣ) (i : Fin (hψ.cornerArc ε ε').numArcs) (b : Bool) :
    ((hψ.cornerArc ε ε').endPoint (i, b)).height = cond b (3 / 4) (1 / 4) :=
  congrArg Prod.snd (hψ.val_endPoint_cornerArc ε ε' (i, b))

/-- The corner arc with both signs `+` times a tangle whose highest end on the edge after the
marked point has sign `-` is a multiple of a tangle with fewer signs `-`. -/
theorem exists_mk_cornerArc_mul (hbad : IsBadArc S (hψ.cornerArc (-1) 1))
    (α : StatedTangle S.punctured) (x : α.End) (hx : α.state x = -1)
    (hedge : SameBoundaryEdge ((hψ.cornerArc 1 1).endPoint ((0 : Fin 1), false)).proj.1
      (α.endPoint x).proj.1)
    (hhigh : ∀ r, ¬α.toTangle.IsAbove x r) :
    ∃ (β : StatedTangle S.punctured) (c : R), β.minusCount < α.minusCount ∧
      ReducedStatedSkeinAlgebra.mk S u (hψ.cornerArc 1 1) * ReducedStatedSkeinAlgebra.mk S u α =
        c • ReducedStatedSkeinAlgebra.mk S u β := by
  classical
  -- the product with the two signs exchanged is a multiple of a bad arc
  let α' : StatedTangle S.punctured := ⟨α.toTangle, update α.state x 1⟩
  let γ : StatedTangle S.punctured := (hψ.cornerArc (-1) 1).stack α'
  let xl : γ.End := (Fin.natAdd 1 x.1, x.2)
  let cr : γ.End := (Fin.castAdd α.numArcs (0 : Fin 1), false)
  have hxl : γ.endPoint xl = heightMap (1 / 2) 0 (α.endPoint x) := by
    simp [γ, xl, α', Tangle.endPoint]
  have hcr : ∀ b, γ.endPoint (Fin.castAdd α.numArcs (0 : Fin 1), b) =
      heightMap (1 / 2) (1 / 2) ((hψ.cornerArc (-1) 1).endPoint ((0 : Fin 1), b)) := by
    intro b
    simp [γ, α', Tangle.endPoint]
  have hh := hψ.height_cornerArc (-1) 1 (0 : Fin 1)
  have hab : γ.toTangle.IsAbove xl cr := by
    refine ⟨by rw [hxl, hcr]; exact hedge.symm, ?_⟩
    rw [hxl, hcr]
    show (1 / 2 : ℝ) * (α.endPoint x).height + 0 <
      1 / 2 * ((hψ.cornerArc (-1) 1).endPoint _).height + 1 / 2
    have h1 := (α.isTangleBand.arc_height x.1 _ (endTime_mem x.2)).2
    change (α.endPoint x).height < 1 at h1
    rw [hh]
    norm_num
    linarith
  have hgap : ∀ r, γ.toTangle.IsAbove xl r → ¬γ.toTangle.IsAbove r cr := by
    rintro ⟨i, d⟩ h₁ h₂
    induction i using Fin.addCases with
    | left i =>
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      have h := h₂.2
      change (γ.endPoint _).height < (γ.endPoint _).height at h
      rw [hcr, hcr] at h
      change (1 / 2 : ℝ) * ((hψ.cornerArc (-1) 1).endPoint _).height + 1 / 2 <
        1 / 2 * ((hψ.cornerArc (-1) 1).endPoint _).height + 1 / 2 at h
      rw [hh, hh] at h
      cases d <;> norm_num at h
    | right i =>
      refine hhigh (i, d) ⟨?_, ?_⟩
      · simpa [γ, xl, α', Tangle.endPoint, heightMap] using h₁.1
      · have h := h₁.2
        simp [γ, xl, α', Tangle.endPoint, FramedPoint.height, heightMap] at h
        exact h
  have hsl : γ.state xl = 1 := by simp [γ, xl, α']
  have hsh : γ.state cr = -1 := by
    simp only [γ, cr]
    rfl
  obtain ⟨β, hm, hmk⟩ := γ.exists_mk_swap_minusCount S.puncturedOrientation u xl cr hab hsl hsh hgap
  have hswap : (⟨γ.toTangle, γ.state ∘ Equiv.swap xl cr⟩ : StatedTangle S.punctured) =
      (hψ.cornerArc 1 1).stack α := by
    refine ((hψ.cornerArc (-1) 1).stack_state_comp_swap α' ((0 : Fin 1), false) x).trans ?_
    congr 1
    · refine congrArg (StatedTangle.mk _) (funext fun ⟨i, d⟩ => ?_)
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      cases d <;> simp [α']
    · refine congrArg (StatedTangle.mk _) ?_
      show update (update α.state x 1) x (-1) = α.state
      rw [update_idem, ← hx, update_eq_self]
  have hcount : γ.minusCount = α.minusCount := by
    have hC : (hψ.cornerArc (-1) 1).minusCount = 1 := by
      rw [← (hψ.cornerArc (-1) 1).minusCount_update (x := ((0 : Fin 1), false)) rfl,
        add_eq_right, StatedTangle.minusCount_eq_zero_iff]
      rintro ⟨i, d⟩
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      cases d <;> simp
    have h := α.minusCount_update hx
    simp only [γ, StatedTangle.minusCount_stack, hC, α']
    omega
  have hzero : ReducedStatedSkeinAlgebra.mk S u γ = 0 := by
    rw [← ReducedStatedSkeinAlgebra.mk_mul_mk, ReducedStatedSkeinAlgebra.mk_eq_zero S hbad,
      zero_mul]
  have e := congrArg (ReducedStatedSkeinAlgebra.quotientMap S u) hmk
  rw [map_add, map_smul, map_smul] at e
  change ReducedStatedSkeinAlgebra.mk S u γ = (u : R) ^ 4 •
    ReducedStatedSkeinAlgebra.mk S u _ + (↑u⁻¹ : R) • ReducedStatedSkeinAlgebra.mk S u β at e
  rw [hzero, hswap, ← ReducedStatedSkeinAlgebra.mk_mul_mk] at e
  refine ⟨β, -((↑(u ^ 4)⁻¹ : R) * ↑u⁻¹), by omega, ?_⟩
  have e' := congrArg (fun z => (↑(u ^ 4)⁻¹ : R) • z) e
  simp only [smul_zero, smul_add, smul_smul, ← Units.val_pow_eq_pow_val, Units.inv_mul,
    one_smul] at e'
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left e'.symm

end IsCornerChart

end Canon.Skein

end
