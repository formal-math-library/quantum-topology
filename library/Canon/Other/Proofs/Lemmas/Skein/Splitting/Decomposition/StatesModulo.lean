import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.EndReorder
import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.Consecutive
import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.EndHeights
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.EndOrder

/-!
# States and height orders modulo tangles with fewer ends

Modulo classes of tangles with fewer ends, the class of a stated tangle changes by a unit when two
consecutive ends with different signs exchange them. So it is a unit times the class with
increasing states. Two consecutive ends of an embedded diagram exchange their heights up to a
unit when their signs are equal or have one of the two orders, so with any signs it is a unit
times the class with any other heights and increasing states, modulo fewer ends.

## Main results

* `Canon.Skein.StatedTangle.exists_increasing_modulo`
* `Canon.Skein.StatedTangle.exists_increasing_withEndHeights_modulo`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] (o : ManifoldOrientation (𝓡∂ 2) F) {R : Type*} [CommRing R] (u : Rˣ)

/-- The span of the classes of stated tangles with fewer ends. -/
def fewerEnds (n : F → ℕ) : Submodule R (StatedSkeinAlgebra o u) :=
  Submodule.span R {x | ∃ γ : StatedTangle F, γ.endsOn < n ∧ x = StatedSkeinAlgebra.mk o u γ}

/-- The classes of two stated tangles differ by a unit factor modulo fewer ends. -/
def EqModulo (n : F → ℕ) (α β : StatedTangle F) : Prop :=
  ∃ c : Rˣ, StatedSkeinAlgebra.mk o u α - (c : R) • StatedSkeinAlgebra.mk o u β ∈ fewerEnds o u n

variable {o u}

lemma EqModulo.of_eq {n : F → ℕ} {α β : StatedTangle F} (c : Rˣ)
    (h : StatedSkeinAlgebra.mk o u α = (c : R) • StatedSkeinAlgebra.mk o u β) : EqModulo o u n α β
        :=
  ⟨c, by rw [h, sub_self]; exact zero_mem _⟩

lemma EqModulo.symm {n : F → ℕ} {α β : StatedTangle F} (h : EqModulo o u n α β) :
    EqModulo o u n β α := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c⁻¹, ?_⟩
  have := (fewerEnds o u n).smul_mem (-(↑c⁻¹ : R)) hc
  rwa [neg_smul, smul_sub, neg_sub, smul_smul, Units.inv_mul, one_smul] at this

lemma EqModulo.trans {n : F → ℕ} {α β γ : StatedTangle F} (h : EqModulo o u n α β)
    (h' : EqModulo o u n β γ) : EqModulo o u n α γ := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, hd⟩ := h'
  refine ⟨c * d, ?_⟩
  have := add_mem hc ((fewerEnds o u n).smul_mem (c : R) hd)
  rwa [smul_sub, smul_smul, sub_add_sub_cancel, ← Units.val_mul] at this

/-- Of two signs that differ and are not `a` and `-a`, the second is `a` and the first `-a`. -/
private lemma units_of_not {a b c : ℤˣ} (h : ¬(b = c ∨ b = a ∧ c = -a)) : c = a ∧ b = -a := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases Int.units_eq_one_or c with rfl | rfl <;> simp at h ⊢

namespace StatedTangle

variable [T2Space F]

variable (o u) in
/-- Exchanging the signs of two consecutive ends, the higher `-` and the lower `+`, costs a unit
modulo fewer ends. -/
lemma eqModulo_swap (α : StatedTangle F) {p q : α.End} (hpq : α.toTangle.IsAbove p q)
    (hp : α.state p = 1) (hq : α.state q = -1)
    (hgap : ∀ r, α.toTangle.IsAbove p r → ¬α.toTangle.IsAbove r q) :
    EqModulo o u α.endsOn α ⟨α.toTangle, α.state ∘ Equiv.swap p q⟩ := by
  classical
  obtain ⟨β, g, hg, hgz, -, hmk⟩ :=
    StatedSkeinAlgebra.exists_mk_swap_of_consecutive o u α p q hpq hp hq hgap
  refine ⟨u ^ 4, ?_⟩
  rw [hmk, Units.val_pow_eq_pow_val, add_sub_cancel_left]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, ?_, rfl⟩)
  let G : ∀ y, {z : β.End // SameBoundaryEdge y (β.endPoint z).proj.1} →
      {w : α.End // SameBoundaryEdge y (α.endPoint w).proj.1} := fun y z => ⟨g z.1, by
    have h := (hgz z.1).2.2.1
    refine z.2.trans ?_
    unfold SameBoundaryEdge at h ⊢
    rw [← connectedComponentIn_eq h]
    exact α.toTangle.sameBoundaryEdge_endPoint _⟩
  have hG : ∀ y, Injective (G y) := fun y z z' e => Subtype.ext (hg (congrArg Subtype.val e))
  refine Pi.lt_def.2 ⟨fun y => Nat.card_le_card_of_injective _ (hG y),
    (α.endPoint p).proj.1, ?_⟩
  simp only [Tangle.endsOn, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_of_notMem _ (hG _)
    (b := ⟨p, α.toTangle.sameBoundaryEdge_endPoint p⟩)
    fun ⟨z, hz⟩ => (hgz z.1).1 (congrArg Subtype.val hz)

variable (o u) in
/-- A stated tangle is a unit times itself with increasing states and as many signs `+` on every
edge, modulo fewer ends. -/
theorem exists_increasing_modulo (α : StatedTangle F) :
    ∃ s, IsIncreasing ⟨α.toTangle, s⟩ ∧ plusOn ⟨α.toTangle, s⟩ = α.plusOn ∧
      EqModulo o u α.endsOn α ⟨α.toTangle, s⟩ := by
  induction hd : α.disorder using Nat.strong_induction_on generalizing α with
  | _ d ih =>
    by_cases hinc : α.IsIncreasing
    · exact ⟨α.state, hinc, rfl, .of_eq 1 (by simp)⟩
    obtain ⟨p, q, hab, hp, hq, hgap⟩ := exists_descent hinc
    obtain ⟨s, hs, hplus, h⟩ := ih _ (hd ▸ disorder_swap_lt hab hp hq) _ rfl
    refine ⟨s, hs, hplus.trans ?_, (eqModulo_swap o u α hab hp hq hgap).trans h⟩
    funext x
    refine Nat.card_congr ((Equiv.swap p q).subtypeEquiv fun r => ?_)
    refine and_congr ?_ (by simp)
    have hsymm : ∀ {y z : F}, SameBoundaryEdge y z →
        (SameBoundaryEdge x y ↔ SameBoundaryEdge x z) := fun {y z} e => by
      refine ⟨fun h' => h'.trans e, fun h' => ?_⟩
      unfold SameBoundaryEdge at *
      rw [connectedComponentIn_eq h', ← connectedComponentIn_eq e]
      exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨z, e⟩)
    rcases eq_or_ne r p with rfl | hrp
    · rw [Equiv.swap_apply_left]
      exact hsymm hab.1
    rcases eq_or_ne r q with rfl | hrq
    · rw [Equiv.swap_apply_right]
      exact (hsymm hab.1).symm
    rw [Equiv.swap_apply_of_ne_of_ne hrp hrq]

variable (o u) in
/-- Two consecutive ends exchange their heights up to a unit when their signs are equal or are `a`
below and `-a` above, for a sign `a` fixed by their order on the edge. -/
lemma exists_exchange_sign [SigmaCompactSpace F] (α : StatedTangle F)
    (hT : α.toTangle.IsEmbeddedDiagram) (w : α.End → Ioo (0 : ℝ) 1) (hw) {p q : α.End}
    (hc : α.toTangle.endComponent p = α.toTangle.endComponent q) (hlt : w p < w q)
    (hgap : ∀ e, α.toTangle.endComponent e = α.toTangle.endComponent p →
      ¬(w p < w e ∧ w e < w q)) (hw') :
    ∃ a : ℤˣ, ∀ s : α.End → ℤˣ, (s p = s q ∨ s p = a ∧ s q = -a) →
      ∃ c : Rˣ, StatedSkeinAlgebra.mk o u ⟨hT.withEndHeights w hw, s⟩ =
        (c : R) • StatedSkeinAlgebra.mk o u ⟨hT.withEndHeights (w ∘ Equiv.swap p q) hw', s⟩ := by
  obtain ⟨ψ, v, v', hψ, hne, hxp, hxq⟩ := α.exists_chart_endPoints hT hc hlt o
  have heq : ∀ s : α.End → ℤˣ, s p = s q → ∃ c : R, IsUnit c ∧
      StatedSkeinAlgebra.mk o u ⟨hT.withEndHeights w hw, s⟩ =
        c • StatedSkeinAlgebra.mk o u ⟨hT.withEndHeights (w ∘ Equiv.swap p q) hw', s⟩ := fun s hs =>
    exists_mk_withEndHeights_swap_of_eq (⟨α.toTangle, s⟩ : StatedTangle F) hT hw hc hlt hgap hw' hs
  rcases hne.lt_or_gt with hvv | hvv
  · refine ⟨1, fun s hs => ?_⟩
    rcases hs with hs | ⟨hp, hq⟩
    · obtain ⟨c, hc', h⟩ := heq s hs
      exact ⟨hc'.unit, h⟩
    · exact ⟨u ^ 2, (mk_withEndHeights_exchange (R := R) (A := u) (⟨α.toTangle, s⟩ : StatedTangle F)
        hT hψ hxp hxq hvv hw hlt hgap hw').2.1 hp hq⟩
  · refine ⟨-1, fun s hs => ?_⟩
    obtain ⟨c, hc', h⟩ : ∃ c : R, IsUnit c ∧
        StatedSkeinAlgebra.mk o u ⟨hT.withEndHeights w hw, s⟩ =
          c • StatedSkeinAlgebra.mk o u ⟨hT.withEndHeights (w ∘ Equiv.swap p q) hw', s⟩ := by
      rcases hs with hs | ⟨hp, hq⟩
      · exact heq s hs
      · exact exists_mk_withEndHeights_swap_of_precedes (⟨α.toTangle, s⟩ : StatedTangle F) hT hw hc
          hlt hgap hw' hψ hxp hxq hvv hp (by simpa using hq)
    exact ⟨hc'.unit, h⟩

/-- The class of an embedded diagram is a unit times that with any other heights of the ends and
increasing states, modulo fewer ends. -/
theorem exists_increasing_withEndHeights_modulo [SigmaCompactSpace F] (α : StatedTangle F)
    (hT : α.toTangle.IsEmbeddedDiagram) {v : α.End → Ioo (0 : ℝ) 1}
    (hv : Injective fun p => (α.toTangle.endComponent p, v p)) :
    ∃ s, IsIncreasing ⟨hT.withEndHeights v hv, s⟩ ∧
      plusOn ⟨hT.withEndHeights v hv, s⟩ = α.plusOn ∧
      EqModulo o u α.endsOn α ⟨hT.withEndHeights v hv, s⟩ := by
  classical
  have hends : ∀ w hw, (hT.withEndHeights w hw).endsOn = α.endsOn := fun w hw => rfl
  -- signs of a consecutive pair may be exchanged either way
  have hswap : ∀ (w hw) (s : α.End → ℤˣ) (p q : α.End),
      α.toTangle.endComponent p = α.toTangle.endComponent q → w p < w q →
      (∀ e, α.toTangle.endComponent e = α.toTangle.endComponent p → ¬(w p < w e ∧ w e < w q)) →
      EqModulo o u α.endsOn ⟨hT.withEndHeights w hw, s⟩
        ⟨hT.withEndHeights w hw, s ∘ Equiv.swap p q⟩ := by
    intro w hw s p q hc hlt hgap
    have habove : ∀ x y, (hT.withEndHeights w hw).IsAbove x y ↔
        α.toTangle.endComponent x = α.toTangle.endComponent y ∧ w x < w y := fun x y => by
      show SameBoundaryEdge _ _ ∧ _ < _ ↔ _
      rw [show ((hT.withEndHeights w hw).endPoint x).height = (w x : ℝ) from
          congrArg Prod.snd (hT.proj_endPoint_withEndHeights hw x),
        show ((hT.withEndHeights w hw).endPoint y).height = (w y : ℝ) from
          congrArg Prod.snd (hT.proj_endPoint_withEndHeights hw y)]
      exact and_congr (Tangle.sameBoundaryEdge_iff_endComponent_eq x y) Iff.rfl
    have key : ∀ t : α.End → ℤˣ, t p = 1 → t q = -1 →
        EqModulo o u α.endsOn ⟨hT.withEndHeights w hw, t⟩
          ⟨hT.withEndHeights w hw, t ∘ Equiv.swap p q⟩ := fun t hp hq =>
      hends w hw ▸ eqModulo_swap o u ⟨hT.withEndHeights w hw, t⟩ ((habove p q).2 ⟨hc, hlt⟩) hp hq
        fun r hr hr' => hgap r ((habove p r).1 hr).1.symm ⟨((habove p r).1 hr).2,
          ((habove r q).1 hr').2⟩
    rcases Int.units_eq_one_or (s p) with hp | hp <;>
      rcases Int.units_eq_one_or (s q) with hq | hq
    · rw [show s ∘ Equiv.swap p q = s by
        funext x; simp [Equiv.apply_swap_eq_self (hp.trans hq.symm)]]
      exact .of_eq 1 (by simp)
    · exact key s hp hq
    · refine EqModulo.symm ?_
      have := key (s ∘ Equiv.swap p q) (by simp [hq]) (by simp [hp])
      rwa [show (s ∘ Equiv.swap p q) ∘ Equiv.swap p q = s by funext x; simp] at this
    · rw [show s ∘ Equiv.swap p q = s by
        funext x; simp [Equiv.apply_swap_eq_self (hp.trans hq.symm)]]
      exact .of_eq 1 (by simp)
  have hreorder : EqModulo o u α.endsOn α ⟨hT.withEndHeights v hv, α.state⟩ := by
    have hown := Tangle.injective_endComponent_height (T := α.toTangle)
    refine EqModulo.trans (.of_eq 1 (by
      simpa using StatedSkeinAlgebra.mk_congr
        (isIsotopic_withEndHeights α hT hown fun p q _ => Iff.rfl))) ?_
    refine rel_withEndHeights_of_forall_exchange α hT (r := EqModulo o u α.endsOn)
      (fun h => .of_eq 1 (by simpa using StatedSkeinAlgebra.mk_congr h)) EqModulo.trans hown hv
      fun w hw p q hc hlt hgap _ _ hw' => ?_
    obtain ⟨a, ha⟩ := exists_exchange_sign o u α hT w hw hc hlt hgap hw'
    have hgap' : ∀ e, α.toTangle.endComponent e = α.toTangle.endComponent q →
        ¬((w ∘ Equiv.swap p q) q < (w ∘ Equiv.swap p q) e ∧
          (w ∘ Equiv.swap p q) e < (w ∘ Equiv.swap p q) p) := by
      intro e he
      simp only [comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      rcases eq_or_ne e p with rfl | hep
      · simp
      rcases eq_or_ne e q with rfl | heq
      · simp
      rw [Equiv.swap_apply_of_ne_of_ne hep heq]
      exact hgap e (he.trans hc.symm)
    have hlt' : (w ∘ Equiv.swap p q) q < (w ∘ Equiv.swap p q) p := by simpa using hlt
    by_cases hs : α.state p = α.state q ∨ α.state p = a ∧ α.state q = -a
    · obtain ⟨c, hc'⟩ := ha α.state hs
      exact .of_eq c hc'
    obtain ⟨c, hc'⟩ := ha (α.state ∘ Equiv.swap p q) (by
      simp only [comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact Or.inr (units_of_not hs))
    refine (hswap w hw α.state p q hc hlt hgap).trans ((EqModulo.of_eq c hc').trans ?_)
    have := hswap _ hw' (α.state ∘ Equiv.swap p q) q p hc.symm hlt' hgap'
    rwa [show (α.state ∘ Equiv.swap p q) ∘ Equiv.swap q p = α.state by
      funext x; simp [Equiv.swap_comm q p]] at this
  obtain ⟨s, hs, hplus, h⟩ := exists_increasing_modulo o u
    (⟨hT.withEndHeights v hv, α.state⟩ : StatedTangle F)
  exact ⟨s, hs, hplus.trans rfl, hreorder.trans (hends v hv ▸ h)⟩

end StatedTangle

end Canon.Skein

end
