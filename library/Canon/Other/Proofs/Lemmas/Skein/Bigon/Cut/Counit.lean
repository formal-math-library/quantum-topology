import Canon.Other.Proofs.Lemmas.Skein.Bigon.Cut.Restate
import Canon.Other.Proofs.Lemmas.Skein.Bigon.Cut.StateSum
import Canon.Other.Proofs.Lemmas.Skein.Stated.ReversedCap

/-!
# The counit at one edge of the bigon

Let `φ` be an isomorphism of the bigon algebra with `O_{q²}(SL(2))` with the standard values on
the four arcs and `ε` its composite with the counit. Every stated tangle is the sum, over new
signs at its ends on the right edge, of the value of `ε` at the tangle with the new signs times
the parallel arcs from the new to the old signs; the same holds at the left edge.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.BigonSkeinAlgebra

open Bigon StatedSkeinAlgebra
open CoordinateSL2 (gen)

variable {R : Type*} [CommRing R] {u : Rˣ} {α α' αA αB β γ : StatedTangle bigon.punctured}

/-- The values of small arcs with all four pairs of signs. -/
lemma mk_capExtension_value {a b : ℤˣ} (h : IsCapExtension bigon.puncturedOrientation a b β α) :
    mk bigon.puncturedOrientation u α =
      (capValue u a b : R) • mk bigon.puncturedOrientation u β := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl
  · simp [capValue, mk_capExtension_self h]
  · simpa [capValue] using mk_capExtension h
  · simpa [capValue] using mk_capExtension_reversed (u := u) h
  · simp [capValue, mk_capExtension_self h]

variable (ε : BigonSkeinAlgebra u →ₐ[R] R)

/-- The sum over new signs at the right edge of `ε` of the tangle with these signs times the
words of arcs from the new to the old signs. -/
def rightSum (α : StatedTangle bigon.punctured) : BigonSkeinAlgebra u :=
  stateSum u (rightList α) (rightSign α) fun g => ε (mk _ u (restate α g))

lemma rightSum_isotopyStep (h : α.IsotopyStep β) : rightSum ε α = rightSum ε β := by
  obtain ⟨φ, hL, hσ, hg⟩ := exists_height_map h
  rw [rightSum, rightSum, hL]
  refine stateSum_map (hL ▸ nodup_rightList) hσ fun g g' e => ?_
  exact congrArg ε (mk_congr (hg g g' e))

/-- A rule that holds with all signs at the right edge holds for the sums, if the tangles have
the same ends there. -/
lemma rightSum_eq_combination
    (hβ : ∀ q, (stripInv q.1.1).1 = 1 → (q ∈ α.statedEnds ↔ q ∈ β.statedEnds))
    (hγ : ∀ q, (stripInv q.1.1).1 = 1 → (q ∈ α.statedEnds ↔ q ∈ γ.statedEnds)) (a b : R)
    (h : ∀ g, ε (mk _ u (restate α g)) =
      a * ε (mk _ u (restate β g)) + b * ε (mk _ u (restate γ g))) :
    rightSum ε α = a • rightSum ε β + b • rightSum ε γ := by
  have key : ∀ δ, (∀ q, (stripInv q.1.1).1 = 1 → (q ∈ α.statedEnds ↔ q ∈ δ.statedEnds)) →
      rightSum ε δ = stateSum u (rightList α) (rightSign α) fun g => ε (mk _ u (restate δ g)) := by
    intro δ hδ
    have hm : ∀ k, k ∈ rightHeights δ ↔ k ∈ rightHeights α := fun k => by
      simp only [mem_rightHeights_iff_statedEnds]
      exact exists_congr fun q => ⟨fun ⟨hq, h1, h2⟩ => ⟨(hδ q h1).2 hq, h1, h2⟩,
        fun ⟨hq, h1, h2⟩ => ⟨(hδ q h1).1 hq, h1, h2⟩⟩
    rw [rightSum, rightList_eq pairwise_rightList fun k => (mem_rightList.trans (hm k).symm)]
    refine stateSum_congr nodup_rightList (fun k hk => ?_) fun g g' hg =>
      congrArg (fun T => ε (mk _ u T)) (restate_congr fun j hj =>
        hg j (mem_rightList.2 ((hm j).1 hj)))
    obtain ⟨q, hq, hr, rfl⟩ := mem_rightHeights_iff_statedEnds.1 (mem_rightList.1 hk)
    rw [rightSign_eq hq hr, rightSign_eq ((hδ q hr).1 hq) hr]
  rw [key β hβ, key γ hγ, ← stateSum_add_smul, rightSum]
  simp only [← h]

lemma rightSum_kauffman (h : IsStatedKauffmanTriple bigon.puncturedOrientation α αA αB) :
    rightSum ε α =
      ((u ^ 2 : Rˣ) : R) • rightSum ε αA + (↑(u ^ 2)⁻¹ : R) • rightSum ε αB := by
  obtain ⟨ψ, c, r, K, E, hψ, hk, hX, hA, hB⟩ := h
  have he : ∀ {δ : StatedTangle bigon.punctured} {S : Set (EuclideanSpace ℝ (Fin 3))},
      AgreesInColumn (ψ ∘ planePoint) modelBox c r K E S ∅ δ → δ.statedEnds = E := fun h' => by
    rw [h'.2, columnEnds, image_empty, union_empty]
  refine rightSum_eq_combination ε (fun q _ => by rw [he hX, he hA])
    (fun q _ => by rw [he hX, he hB]) _ _ fun g => ?_
  have hg : ∀ {δ : StatedTangle bigon.punctured} {S : Set (EuclideanSpace ℝ (Fin 3))},
      AgreesInColumn (ψ ∘ planePoint) modelBox c r K E S ∅ δ →
      AgreesInColumn (ψ ∘ planePoint) modelBox c r K (restateEnd g '' E) S ∅ (restate δ g) :=
    fun h' => by simpa using agrees_restate h' g
  rw [mk_kauffman ⟨ψ, c, r, K, _, hψ, hk, hg hX, hg hA, hg hB⟩, map_add, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul]

lemma rightSum_trivialLoop (h : IsStatedTrivialLoop bigon.puncturedOrientation β α) :
    rightSum ε α =
      -(((u ^ 2 : Rˣ) : R) ^ 2 + (↑(u ^ 2)⁻¹ : R) ^ 2) • rightSum ε β := by
  obtain ⟨ψ, c, r, hψ, hk, hα⟩ := h
  have he : α.statedEnds = β.statedEnds := by rw [hα.2, columnEnds, image_empty, union_empty]
  refine (rightSum_eq_combination ε (β := β) (γ := β) (fun q _ => by rw [he])
    (fun q _ => by rw [he])
    (-(((u ^ 2 : Rˣ) : R) ^ 2 + (↑(u ^ 2)⁻¹ : R) ^ 2)) 0 fun g => ?_).trans (by simp)
  have hg := agrees_restate hα g
  rw [image_empty, ← statedEnds_restate] at hg
  rw [mk_trivialLoop (β := restate β g) ⟨ψ, c, r, hψ, hk, hg⟩, map_smul, smul_eq_mul, zero_mul,
    add_zero]

/-- The heights at the right edge after two further ends at consecutive heights. -/
lemma exists_rightList_insert {x y : ℝ} (hyx : y < x)
    (hm : ∀ k, k ∈ rightHeights α ↔ k = x ∨ k = y ∨ k ∈ rightHeights β)
    (hgap : ∀ k ∈ rightHeights β, k < y ∨ x < k) :
    ∃ l₁ l₂, rightList α = l₁ ++ x :: y :: l₂ ∧ rightList β = l₁ ++ l₂ ∧ l₂.Nodup ∧
      x ∉ l₁ ∧ y ∉ l₁ ∧ x ∉ l₂ ∧ y ∉ l₂ := by
  classical
  have h₁ : ((rightList β).filter fun k => decide (x < k)).Pairwise (· > ·) :=
    pairwise_rightList.filter _
  have h₂ : ((rightList β).filter fun k => decide (k < y)).Pairwise (· > ·) :=
    pairwise_rightList.filter _
  refine ⟨(rightList β).filter fun k => decide (x < k),
    (rightList β).filter fun k => decide (k < y), rightList_eq ?_ fun k => ?_,
    rightList_eq ?_ fun k => ?_, nodup_rightList.filter _, ?_, ?_, ?_, ?_⟩
  · simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons, List.mem_filter,
      decide_eq_true_eq]
    refine ⟨h₁, ⟨?_, fun k hk => hk.2, h₂⟩, fun a ha b hb => ?_⟩
    · rintro k (rfl | hk)
      exacts [hyx, hk.2.trans hyx]
    · rcases hb with rfl | rfl | hb
      exacts [ha.2, hyx.trans ha.2, (hb.2.trans hyx).trans ha.2]
  · simp only [hm, List.mem_append, List.mem_cons, List.mem_filter, mem_rightList,
      decide_eq_true_eq]
    exact ⟨by tauto, by
      rintro (h | h | h)
      exacts [.inr (.inl h), .inr (.inr (.inl h)),
        (hgap k h).elim (fun hk => .inr (.inr (.inr ⟨h, hk⟩))) fun hk => .inl ⟨h, hk⟩]⟩
  · simp only [List.pairwise_append, List.mem_filter, decide_eq_true_eq]
    exact ⟨h₁, h₂, fun a ha b hb => (hb.2.trans hyx).trans ha.2⟩
  · simp only [List.mem_append, List.mem_filter, mem_rightList, decide_eq_true_eq]
    exact ⟨by tauto, fun h => (hgap k h).elim (fun hk => .inr ⟨h, hk⟩) fun hk => .inl ⟨h, hk⟩⟩
  all_goals simp only [List.mem_filter, decide_eq_true_eq, not_and, not_lt]
  exacts [fun _ => le_rfl, fun _ => hyx.le, fun _ => hyx.le, fun _ => le_rfl]

section Edge

variable {ψ : EuclideanHalfSpace 2 → bigon.punctured} {c r : ℝ}

/-- All ends in a column at the boundary lie on one edge. -/
lemma stripInv_column (hψ : IsPositiveHalfPlaneChart bigon.puncturedOrientation ψ)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p 0 = 0) :
    (stripInv (column (ψ ∘ halfPlanePoint) c r p).1).1 = (stripInv (ψ (halfPlanePoint 0))).1 :=
  stripInv_eq_of_sameBoundaryEdge
    (hψ.sameBoundaryEdge (by simp [halfPlanePoint, hp]) (by simp [halfPlanePoint]))

lemma rightSum_capExtension {a b : ℤˣ}
    (h : IsCapExtension bigon.puncturedOrientation a b β α) :
    rightSum ε α = capValue u a b • rightSum ε β := by
  obtain ⟨ψ, c, r, hψ, hk, hgap, hα⟩ := h
  have hr := hk.1
  set H := column (ψ ∘ halfPlanePoint) c r capHighEnd
  set L := column (ψ ∘ halfPlanePoint) c r capLowEnd
  have hE : α.statedEnds = β.statedEnds ∪ {(H, a), (L, b)} := by rw [hα.2, columnEnds, image_pair]
  have hH : (stripInv H.1).1 = (stripInv (ψ (halfPlanePoint 0))).1 :=
    stripInv_column hψ (by simp [capHighEnd])
  have hL : (stripInv L.1).1 = (stripInv (ψ (halfPlanePoint 0))).1 :=
    stripInv_column hψ (by simp [capLowEnd])
  have hcap : ∀ g, mk bigon.puncturedOrientation u (restate α g) =
      capValue u (restateEnd g (H, a)).2 (restateEnd g (L, b)).2 •
        mk bigon.puncturedOrientation u (restate β g) := fun g => by
    refine mk_capExtension_value ⟨ψ, c, r, hψ, hk, hgap, ?_⟩
    have h' := agrees_restate hα g
    rw [image_pair, ← statedEnds_restate] at h'
    exact h'
  by_cases hx : (stripInv (ψ (halfPlanePoint 0))).1 = 1
  · have hrH : (stripInv H.1).1 = 1 := hH.trans hx
    have hrL : (stripInv L.1).1 = 1 := hL.trans hx
    have hHz : H.2 = c + r / 4 := by simp [H, column, capHighEnd]; ring
    have hLz : L.2 = c - r / 4 := by simp [L, column, capLowEnd]; ring
    have hgap' : ∀ k ∈ rightHeights β, k < L.2 ∨ H.2 < k := fun k hk' => by
      obtain ⟨p, hp, rfl⟩ := mem_rightHeights.1 hk'
      rw [hHz, hLz]
      by_contra hcon
      push Not at hcon
      exact hgap _ (β.toTangle.endPoint_mem_support p) (sameBoundaryEdge_of_right hx hp)
        ⟨by linarith [hcon.1], by linarith [hcon.2]⟩
    have hm : ∀ k, k ∈ rightHeights α ↔ k = H.2 ∨ k = L.2 ∨ k ∈ rightHeights β := fun k => by
      simp only [mem_rightHeights_iff_statedEnds, hE]
      constructor
      · rintro ⟨q, hq | rfl | rfl, hq', rfl⟩
        exacts [.inr (.inr ⟨q, hq, hq', rfl⟩), .inl rfl, .inr (.inl rfl)]
      · rintro (rfl | rfl | ⟨q, hq, hq', rfl⟩)
        exacts [⟨(H, a), .inr (.inl rfl), hrH, rfl⟩, ⟨(L, b), .inr (.inr rfl), hrL, rfl⟩,
          ⟨q, .inl hq, hq', rfl⟩]
    obtain ⟨l₁, l₂, eα, eβ, hn, hx₁, hy₁, hx₂, hy₂⟩ :=
      exists_rightList_insert (by linarith : L.2 < H.2) hm hgap'
    have hσ : ∀ k ∈ rightList β, rightSign β k = rightSign α k := fun k hk' => by
      obtain ⟨q, hq, hq', rfl⟩ := mem_rightHeights_iff_statedEnds.1 (mem_rightList.1 hk')
      rw [rightSign_eq hq hq', rightSign_eq (hE ▸ .inl hq) hq']
    have hσH : rightSign α H.2 = a := rightSign_eq (q := (H, a)) (hE ▸ .inr (.inl rfl)) hrH
    have hσL : rightSign α L.2 = b := rightSign_eq (q := (L, b)) (hE ▸ .inr (.inr rfl)) hrL
    rw [rightSum, rightSum, eα, eβ, stateSum_cap (by linarith : H.2 ≠ L.2) hn hx₂ hy₂
      (fun k hk' => hσ k (eβ ▸ List.mem_append_right _ hk')) hx₁ hy₁
      (fun k hk' => hσ k (eβ ▸ List.mem_append_left _ hk'))
      (f' := fun g => ε (mk _ u (restate β g))) (fun g => ?_) fun g g' hg => ?_, hσH, hσL]
    · rw [hcap g, map_smul, smul_eq_mul]
      simp [restateEnd, hrH, hrL]
    · exact congrArg (fun T => ε (mk _ u T)) (restate_congr fun j hj =>
        hg j (eβ ▸ mem_rightList.2 hj))
  · have hq : ∀ q, (stripInv q.1.1).1 = 1 → (q ∈ α.statedEnds ↔ q ∈ β.statedEnds) := by
      intro q hq'
      rw [hE]
      refine ⟨?_, .inl⟩
      rintro (hq | rfl | rfl)
      exacts [hq, absurd (hH.symm.trans hq') hx, absurd (hL.symm.trans hq') hx]
    refine (rightSum_eq_combination ε (β := β) (γ := β) hq hq (capValue u a b) 0
      fun g => ?_).trans (by simp)
    rw [hcap g, map_smul, smul_eq_mul, zero_mul, add_zero]
    simp [restateEnd, hH, hL, hx]

lemma rightSum_boundaryTriple (h : IsBoundaryTriple bigon.puncturedOrientation α α' β) :
    rightSum ε α = (u : R) ^ 4 • rightSum ε α' + (↑u⁻¹ : R) • rightSum ε β := by
  obtain ⟨ψ, c, r, K, E, hψ, hk, hgap, hA, hA', hB⟩ := h
  have hr := hk.1
  set H := column (ψ ∘ halfPlanePoint) c r strandHighEnd
  set L := column (ψ ∘ halfPlanePoint) c r strandLowEnd
  have hEβ : β.statedEnds = E := by rw [hB.2, columnEnds, image_empty, union_empty]
  have hE : α.statedEnds = E ∪ {(H, -1), (L, 1)} := by rw [hA.2, columnEnds, image_pair]
  have hE' : α'.statedEnds = E ∪ {(H, 1), (L, -1)} := by rw [hA'.2, columnEnds, image_pair]
  have hH : (stripInv H.1).1 = (stripInv (ψ (halfPlanePoint 0))).1 :=
    stripInv_column hψ (by simp [strandHighEnd])
  have hL : (stripInv L.1).1 = (stripInv (ψ (halfPlanePoint 0))).1 :=
    stripInv_column hψ (by simp [strandLowEnd])
  by_cases hx : (stripInv (ψ (halfPlanePoint 0))).1 = 1
  · have hrH : (stripInv H.1).1 = 1 := hH.trans hx
    have hrL : (stripInv L.1).1 = 1 := hL.trans hx
    have hHz : H.2 = c + r / 4 := by simp [H, column, strandHighEnd]; ring
    have hLz : L.2 = c - r / 4 := by simp [L, column, strandLowEnd]; ring
    have hgapE : ∀ q ∈ E, (stripInv q.1.1).1 = 1 → q.1.2 < L.2 ∨ H.2 < q.1.2 := fun q hq hq' => by
      rw [hHz, hLz]
      rw [← hEβ] at hq
      obtain ⟨p, rfl⟩ := hq
      have hkK : β.endPoint p ∈ K := by
        have hsup := β.toTangle.endPoint_mem_support p
        rw [hB.1] at hsup
        refine hsup.resolve_right fun ⟨v, ⟨hv, hvb⟩, e⟩ => ?_
        have hi : (𝓡∂ 2).IsInteriorPoint (ψ (halfPlanePoint v)) := by
          refine hψ.isInteriorPoint ((isInteriorPoint_halfPlane _).2 ?_)
          rw [val_halfPlanePoint hvb.1]
          have := le_of_mem_turnbackModel hv
          simp
          linarith
        refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hi ?_
        have e' : ψ (halfPlanePoint v) = (β.endPoint p).proj.1 := congrArg (·.proj.1) e
        exact e' ▸ β.isTangleBand.end_boundary p.1 p.2
      by_contra hcon
      push Not at hcon
      exact hgap _ hkK (sameBoundaryEdge_of_right hx hq')
        ⟨show c - r < (β.endPoint p).proj.2 by linarith [hcon.1],
          show (β.endPoint p).proj.2 < c + r by linarith [hcon.2]⟩
    have hgap' : ∀ k ∈ rightHeights β, k < L.2 ∨ H.2 < k := fun k hk' => by
      obtain ⟨q, hq, hq', rfl⟩ := mem_rightHeights_iff_statedEnds.1 hk'
      exact hgapE q (hEβ ▸ hq) hq'
    have hm : ∀ {δ : StatedTangle bigon.punctured} {s t : ℤˣ},
        δ.statedEnds = E ∪ {(H, s), (L, t)} →
        ∀ k, k ∈ rightHeights δ ↔ k = H.2 ∨ k = L.2 ∨ k ∈ rightHeights β := by
      intro δ s t hδ k
      simp only [mem_rightHeights_iff_statedEnds, hδ, hEβ]
      constructor
      · rintro ⟨q, hq | rfl | rfl, hq', rfl⟩
        exacts [.inr (.inr ⟨q, hq, hq', rfl⟩), .inl rfl, .inr (.inl rfl)]
      · rintro (rfl | rfl | ⟨q, hq, hq', rfl⟩)
        exacts [⟨(H, s), .inr (.inl rfl), hrH, rfl⟩, ⟨(L, t), .inr (.inr rfl), hrL, rfl⟩,
          ⟨q, .inl hq, hq', rfl⟩]
    obtain ⟨l₁, l₂, eα, eβ, hn, hx₁, hy₁, hx₂, hy₂⟩ :=
      exists_rightList_insert (by linarith : L.2 < H.2) (hm hE) hgap'
    have eα' : rightList α' = rightList α :=
      rightList_eq pairwise_rightList fun k => by rw [mem_rightList, hm hE, hm hE']
    have hold : ∀ k ∈ l₁ ++ l₂, rightSign α' k = rightSign α k ∧
        rightSign β k = rightSign α k := by
      intro k hk'
      obtain ⟨q, hq, hq', rfl⟩ := mem_rightHeights_iff_statedEnds.1
        (mem_rightList.1 (eβ ▸ hk' : k ∈ rightList β))
      have hqE : q ∈ E := hEβ ▸ hq
      have hqα : q ∈ α.statedEnds := by rw [hE]; exact .inl hqE
      have hqα' : q ∈ α'.statedEnds := by rw [hE']; exact .inl hqE
      rw [rightSign_eq hq hq', rightSign_eq hqα hq', rightSign_eq hqα' hq']
      exact ⟨rfl, rfl⟩
    have hσH : rightSign α H.2 = -1 := rightSign_eq (q := (H, -1)) (hE ▸ .inr (.inl rfl)) hrH
    have hσL : rightSign α L.2 = 1 := rightSign_eq (q := (L, 1)) (hE ▸ .inr (.inr rfl)) hrL
    have hσ'H : rightSign α' H.2 = 1 := rightSign_eq (q := (H, 1)) (hE' ▸ .inr (.inl rfl)) hrH
    have hσ'L : rightSign α' L.2 = -1 := rightSign_eq (q := (L, -1)) (hE' ▸ .inr (.inr rfl)) hrL
    have hsame : ∀ g, mk bigon.puncturedOrientation u (restate α' g) = mk _ u (restate α g) :=
      fun g => mk_congr (StatedTangle.isIsotopic_of_statedEnds_eq
        (show α'.support = α.support from hA'.1.trans hA.1.symm) (by
          rw [(agrees_restate hA' g).2, (agrees_restate hA g).2, image_pair, image_pair]
          simp [restateEnd, hrH, hrL, H, L]))
    have hLH : L.2 ≠ H.2 := by linarith
    rw [rightSum, rightSum, rightSum, eα', eα, eβ]
    simp only [hsame]
    refine stateSum_exchange hLH.symm hn hx₂ hy₂ hσH hσL hσ'H hσ'L
      (fun k hk' => (hold k (List.mem_append_right _ hk')).1)
      (fun k hk' => (hold k (List.mem_append_right _ hk')).2) hx₁ hy₁
      (fun k hk' => (hold k (List.mem_append_left _ hk')).1)
      (fun k hk' => (hold k (List.mem_append_left _ hk')).2) (fun g g' hg => ?_) (fun g g' hg => ?_)
      fun g => ?_
    · exact congrArg (fun T => ε (mk _ u T)) (restate_congr fun j hj =>
        hg j (eα ▸ mem_rightList.2 hj))
    · exact congrArg (fun T => ε (mk _ u T)) (restate_congr fun j hj =>
        hg j (eβ ▸ mem_rightList.2 hj))
    · set g₁ := update (update g L.2 1) H.2 (-1)
      set g₂ := update (update g L.2 (-1)) H.2 1
      have hEg : ∀ s t : ℤˣ, restateEnd (update (update g L.2 s) H.2 t) '' E = restateEnd g '' E :=
        fun s t => image_congr fun q hq => by
          simp only [restateEnd]
          split_ifs with hq'
          · have hne := hgapE q hq hq'
            rw [update_of_ne, update_of_ne] <;> intro e <;> rcases hne with h' | h' <;> linarith
          · rfl
      have h₁ := agrees_restate hA g₁
      have h₂ := agrees_restate hA g₂
      have h₃ := agrees_restate hB g
      rw [hEg, image_pair] at h₁ h₂
      rw [image_empty] at h₃
      have e₁ : (restateEnd g₁ (H, -1)).2 = -1 ∧ (restateEnd g₁ (L, 1)).2 = 1 := by
        simp [restateEnd, g₁, hrH, hrL, hLH]
      have e₂ : (restateEnd g₂ (H, -1)).2 = 1 ∧ (restateEnd g₂ (L, 1)).2 = -1 := by
        simp [restateEnd, g₂, hrH, hrL, hLH]
      simp only [H, L] at e₁ e₂
      simp only [e₁.1, e₁.2] at h₁
      simp only [e₂.1, e₂.2] at h₂
      rw [mk_boundaryTriple ⟨ψ, c, r, K, _, hψ, hk, hgap, h₁, h₂, h₃⟩, map_add, map_smul,
        map_smul, smul_eq_mul, smul_eq_mul]
  · have hq : ∀ {δ : StatedTangle bigon.punctured} {s t : ℤˣ},
        δ.statedEnds = E ∪ {(H, s), (L, t)} →
        ∀ q, (stripInv q.1.1).1 = 1 → (q ∈ δ.statedEnds ↔ q ∈ β.statedEnds) := by
      intro δ s t hδ q hq'
      rw [hδ, hEβ]
      refine ⟨?_, .inl⟩
      rintro (hq | rfl | rfl)
      exacts [hq, absurd (hH.symm.trans hq') hx, absurd (hL.symm.trans hq') hx]
    refine rightSum_eq_combination ε (fun q hq' => (hq hE q hq').trans (hq hE' q hq').symm)
      (hq hE) _ _ fun g => ?_
    have h₁ := agrees_restate hA g
    have h₂ := agrees_restate hA' g
    have h₃ := agrees_restate hB g
    rw [image_pair] at h₁ h₂
    rw [image_empty] at h₃
    have e : ∀ s : ℤˣ, (restateEnd g (H, s)).2 = s ∧ (restateEnd g (L, s)).2 = s := fun s => by
      simp [restateEnd, hH, hL, hx]
    simp only [H, L] at e
    simp only [(e _).1, (e _).2] at h₁ h₂
    rw [mk_boundaryTriple ⟨ψ, c, r, K, _, hψ, hk, hgap, h₁, h₂, h₃⟩, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]

end Edge

/-- The sums descend to the algebra. -/
theorem exists_linearMap_rightSum :
    ∃ Ψ : BigonSkeinAlgebra u →ₗ[R] BigonSkeinAlgebra u,
      ∀ α, Ψ (mk _ u α) = rightSum ε α := by
  have hiso : ∀ α β : StatedTangle bigon.punctured, α.IsIsotopic β →
      rightSum ε α = rightSum ε β := fun α β h => by
    induction h with
    | rel _ _ h => exact rightSum_isotopyStep ε h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  let L : TangleModule bigon.punctured R →ₗ[R] BigonSkeinAlgebra u :=
    { toFun := fun x =>
        Finsupp.linearCombination R (Quotient.lift (rightSum ε) hiso) x.coeff
      map_add' := fun x y => by rw [MonoidAlgebra.coeff_add]; exact map_add _ _ _
      map_smul' := fun a x => by rw [MonoidAlgebra.coeff_smul]; exact map_smul _ _ _ }
  have hL : ∀ α, L (freeClass R α) = rightSum ε α := fun α =>
    (Finsupp.linearCombination_single R 1 _).trans (one_smul R _)
  let q : TangleModule bigon.punctured R →ₗ[R] BigonSkeinAlgebra u :=
    (Ideal.Quotient.mkₐ R
      (relatorIdeal (isStackClosed_statedRelators bigon.puncturedOrientation u))).toLinearMap
  have hq : Surjective q := Ideal.Quotient.mk_surjective
  have hker : LinearMap.ker q ≤ LinearMap.ker L := by
    intro x hx
    have hx' : x ∈ Submodule.span R (kauffmanRelators bigon.puncturedOrientation (u ^ 2) ∪
        boundaryRelators bigon.puncturedOrientation u) := Ideal.Quotient.eq_zero_iff_mem.1 hx
    refine Submodule.span_le.2 ?_ hx'
    rintro x ((⟨α, αA, αB, ha, rfl⟩ | ⟨β, α, ha, rfl⟩) |
      ((⟨β, α, ha, rfl⟩ | ⟨s, β, α, ha, rfl⟩) | ⟨α, α', β, ha, rfl⟩))
    · simp [hL, rightSum_kauffman ε ha]
    · simp [hL, rightSum_trivialLoop ε ha]
      module
    · simp [hL, rightSum_capExtension ε ha, capValue]
    · simp [hL, rightSum_capExtension ε ha, capValue]
    · simp [hL, rightSum_boundaryTriple ε ha]
  refine ⟨(Submodule.liftQ (LinearMap.ker q) L hker).comp
    (q.quotKerEquivOfSurjective hq).symm.toLinearMap, fun α => ?_⟩
  show Submodule.liftQ (LinearMap.ker q) L hker
    ((q.quotKerEquivOfSurjective hq).symm (q (freeClass R α))) = _
  rw [show (q.quotKerEquivOfSurjective hq).symm (q (freeClass R α)) =
      Submodule.Quotient.mk (freeClass R α) from (LinearEquiv.symm_apply_eq _).2 rfl,
    Submodule.liftQ_apply, hL]

variable {ε}

/-- On parallel arcs `ε` compares the two sequences of signs. -/
lemma apply_parallelArcs (hε : ∀ ν μ, ε (arc u ν μ) = if ν = μ then 1 else 0) :
    ∀ {n : ℕ} (η μ : Fin n → ℤˣ), ε (parallelArcs u η μ) = if η = μ then 1 else 0
  | 0, η, μ => by simp [parallelArcs_zero, Subsingleton.elim η μ]
  | n + 1, η, μ => by
    rw [← Fin.snoc_init_self η, ← Fin.snoc_init_self μ, parallelArcs_snoc, map_mul, hε,
      apply_parallelArcs hε]
    simp only [Fin.snoc_inj]
    by_cases h₁ : η (Fin.last n) = μ (Fin.last n) <;> by_cases h₂ : Fin.init η = Fin.init μ <;>
      simp [h₁, h₂]

variable {φ : BigonSkeinAlgebra u ≃ₐ[R] CoordinateSL2 (u ^ 4)}

/-- Homomorphisms from the bigon algebra with equal values on the four arcs are equal. -/
lemma algHom_ext_arc (hφ : ∀ ν μ, φ (arc u ν μ) = standardEntry (u ^ 4) ν μ) {B : Type*}
    [Semiring B] [Algebra R B] {f g : BigonSkeinAlgebra u →ₐ[R] B}
    (h : ∀ ν μ, f (arc u ν μ) = g (arc u ν μ)) : f = g := by
  have hgen : ∀ x, ∃ ν μ : ℤˣ, (gen x : CoordinateSL2 (u ^ 4)) = standardEntry (u ^ 4) ν μ := by
    intro x
    rcases x.eq_or with rfl | rfl | rfl | rfl
    exacts [⟨1, 1, by simp [standardEntry]⟩, ⟨1, -1, by simp [standardEntry]⟩,
      ⟨-1, 1, by simp [standardEntry]⟩, ⟨-1, -1, by simp [standardEntry]⟩]
  have hinv : ∀ z, φ (fromEntries u z) = z := DFunLike.congr_fun
    (CoordinateSL2.algHom_ext (f := φ.toAlgHom.comp (fromEntries u)) (g := AlgHom.id R _)
      fun x => by
        obtain ⟨ν, μ, e⟩ := hgen x
        simp [e, fromEntries_standardEntry, hφ])
  have hfg : f.comp (fromEntries u) = g.comp (fromEntries u) := CoordinateSL2.algHom_ext fun x => by
    obtain ⟨ν, μ, e⟩ := hgen x
    simp [e, fromEntries_standardEntry, h]
  refine AlgHom.ext fun x => ?_
  rw [show x = fromEntries u (φ x) from φ.injective (hinv _).symm]
  exact DFunLike.congr_fun hfg (φ x)

/-- The parallel arcs span the bigon algebra. -/
lemma mem_span_parallelArcs (hφ : ∀ ν μ, φ (arc u ν μ) = standardEntry (u ^ 4) ν μ)
    (x : BigonSkeinAlgebra u) :
    x ∈ Submodule.span R {y | ∃ (n : ℕ) (η μ : Fin n → ℤˣ), parallelArcs u η μ = y} := by
  set S := Submodule.span R {y | ∃ L : List (ℤˣ × ℤˣ), arcWord (u := u) L = y}
  suffices hx : x ∈ S by
    refine Submodule.span_mono ?_ hx
    rintro _ ⟨L, rfl⟩
    refine ⟨_, fun i => (L.reverse.get i).1, fun i => (L.reverse.get i).2, ?_⟩
    rw [parallelArcs_eq_arcWord]
    refine congrArg arcWord ?_
    rw [show (fun i => ((L.reverse.get i).1, (L.reverse.get i).2)) = L.reverse.get from rfl,
      List.ofFn_get, List.reverse_reverse]
  have h1 : (1 : BigonSkeinAlgebra u) ∈ S := Submodule.subset_span ⟨[], by simp [arcWord]⟩
  have hmul : ∀ a b, a ∈ S → b ∈ S → a * b ∈ S := fun a b ha hb => by
    refine Submodule.span_induction (p := fun a _ => a * b ∈ S) ?_ (by simp)
      (fun a a' _ _ ha ha' => by rw [add_mul]; exact add_mem ha ha')
      (fun t a _ ha => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha) ha
    rintro _ ⟨L, rfl⟩
    refine Submodule.span_induction (p := fun b _ => arcWord L * b ∈ S) ?_ (by simp)
      (fun b b' _ _ hb hb' => by rw [mul_add]; exact add_mem hb hb')
      (fun t b _ hb => by rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hb) hb
    rintro _ ⟨L', rfl⟩
    exact Submodule.subset_span ⟨L ++ L', by simp [arcWord]⟩
  let A : Subalgebra R (BigonSkeinAlgebra u) := S.toSubalgebra h1 hmul
  have harc : ∀ ν μ, arc u ν μ ∈ A := fun ν μ =>
    Submodule.subset_span ⟨[(ν, μ)], by simp [arcWord]⟩
  let f : BigonSkeinAlgebra u →ₐ[R] A := ((CoordinateSL2.lift (q := u ^ 4)
    (⟨_, harc 1 1⟩ : A) ⟨_, harc 1 (-1)⟩ ⟨_, harc (-1) 1⟩ ⟨_, harc (-1) (-1)⟩
    fun a b h => Subtype.ext (arc_rel (u := u) (by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ <;>
        simp [CoordinateSL2.Rel]))).comp φ.toAlgHom)
  have hf : A.val.comp f = AlgHom.id R _ := algHom_ext_arc hφ fun ν μ => by
    rcases Int.units_eq_one_or ν with rfl | rfl <;> rcases Int.units_eq_one_or μ with rfl | rfl <;>
      simp [f, hφ, standardEntry, CoordinateSL2.values]
  rw [show x = A.val (f x) from (DFunLike.congr_fun hf x).symm]
  exact (f x).2

/-- The composite of an isomorphism with the standard values and the counit, on an arc. -/
lemma counit_arc (hφ : ∀ ν μ, φ (arc u ν μ) = standardEntry (u ^ 4) ν μ) (ν μ : ℤˣ) :
    CoordinateSL2.counit (φ (arc u ν μ)) = if ν = μ then (1 : R) else 0 := by
  rw [hφ]
  rcases Int.units_eq_one_or ν with rfl | rfl <;> rcases Int.units_eq_one_or μ with rfl | rfl <;>
    simp [standardEntry, CoordinateSL2.counit, CoordinateSL2.values]

/-- Every stated tangle is recovered from the counit at its right edge. -/
theorem mk_eq_sum_rightEnds (hφ : ∀ ν μ, φ (arc u ν μ) = standardEntry (u ^ 4) ν μ)
    (T : StatedTangle bigon.punctured) {n : ℕ} (p : Fin n → T.End)
    (hp : StrictMono fun k => (T.endPoint (p k)).height)
    (hr : ∀ e, e ∈ range p ↔ (stripInv (T.endPoint e).proj.1).1 = 1) :
    mk bigon.puncturedOrientation u T = ∑ ν : Fin n → ℤˣ,
      CoordinateSL2.counit (φ (mk _ u ⟨T.toTangle, Function.extend p ν T.state⟩)) •
        parallelArcs u ν (T.state ∘ p) := by
  set ε : BigonSkeinAlgebra u →ₐ[R] R := CoordinateSL2.counit.comp φ.toAlgHom
  have key : ∀ (T : StatedTangle bigon.punctured) {n : ℕ} (p : Fin n → T.End),
      StrictMono (fun k => (T.endPoint (p k)).height) →
      (∀ e, e ∈ range p ↔ (stripInv (T.endPoint e).proj.1).1 = 1) →
      rightSum ε T = ∑ ν : Fin n → ℤˣ, ε (mk _ u ⟨T.toTangle, Function.extend p ν T.state⟩) •
        parallelArcs u ν (T.state ∘ p) := by
    intro T n p hp hr
    set h : Fin n → ℝ := fun k => (T.endPoint (p k)).height with hh
    have hright : ∀ k, (stripInv (T.endPoint (p k)).proj.1).1 = 1 := fun k =>
      (hr _).1 (mem_range_self k)
    have hpi : Injective p := fun a b e =>
      hp.injective (congrArg (fun e => (T.endPoint e).height) e)
    have hL : rightList T = (List.ofFn h).reverse := by
      refine rightList_eq (List.pairwise_reverse.2 (List.pairwise_ofFn.2 fun a b hab => hp hab))
        fun k => ?_
      simp only [List.mem_reverse, List.mem_ofFn, mem_rightHeights]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨p i, hright i, rfl⟩
      · rintro ⟨e, he, rfl⟩
        obtain ⟨i, rfl⟩ := (hr e).2 he
        exact ⟨i, rfl⟩
    have hσ : rightSign T ∘ h = T.state ∘ p := funext fun k => rightSign_height T (hright k)
    rw [rightSum, hL, stateSum_ofFn h hp.injective, hσ]
    refine Finset.sum_congr rfl fun ν _ => ?_
    congr 2
    refine congrArg (mk bigon.puncturedOrientation u)
      (congrArg (StatedTangle.mk T.toTangle) (funext fun e => ?_))
    by_cases he : (stripInv (T.endPoint e).proj.1).1 = 1
    · obtain ⟨i, rfl⟩ := (hr e).2 he
      rw [if_pos he, hpi.extend_apply]
      exact hp.injective.extend_apply ν _ i
    · rw [if_neg he, extend_apply' _ _ _ fun hk => he ((hr e).1 hk)]
  obtain ⟨Ψ, hΨ⟩ := exists_linearMap_rightSum ε
  have hid : Ψ = LinearMap.id := by
    refine LinearMap.ext_on (Submodule.eq_top_iff'.2 (mem_span_parallelArcs hφ)) ?_
    rintro _ ⟨m, η, μ, rfl⟩
    have hr' : ∀ e : (parallelTangle η μ).End,
        e ∈ range (fun i : Fin m => ((i, true) : (parallelTangle η μ).End)) ↔
        (stripInv ((parallelTangle η μ).endPoint e).proj.1).1 = 1 := by
      rintro ⟨i, b⟩
      have hy := sq_arcPos_lt m i
      have e : (stripInv ((parallelTangle η μ).endPoint (i, b)).proj.1).1 = endTime b := by
        show (stripInv (chord (arcPos m i) hy (endTime b))).1 = _
        have hw := halfWidth_pos hy
        simp only [stripInv, chord, val_chordPoint hy (Bigon.endTime_mem b), chordCoord,
          planePoint_zero, planePoint_one]
        rw [show √(1 - arcPos m i ^ 2) = halfWidth (arcPos m i) from rfl,
          mul_div_cancel_right₀ _ hw.ne']
        ring
      rw [e]
      cases b
      · exact iff_of_false (fun ⟨j, hj⟩ => Bool.noConfusion (congrArg Prod.snd hj))
          (by simp [endTime])
      · exact iff_of_true ⟨i, rfl⟩ (by simp [endTime])
    have hm : StrictMono fun i : Fin m => ((parallelTangle η μ).endPoint (i, true)).height :=
      fun a b hab => by
        show endHeight m a false + 1 * (endHeight m a true - endHeight m a false) <
          endHeight m b false + 1 * (endHeight m b true - endHeight m b false)
        simpa using endHeight_strictMono m true hab
    show Ψ (mk _ u (parallelTangle η μ)) = _
    rw [hΨ, key _ (fun i => (i, true)) hm hr']
    have hν : ∀ ν : Fin m → ℤˣ, (⟨(parallelTangle η μ).toTangle,
        Function.extend (fun i => ((i, true) : (parallelTangle η μ).End)) ν
          (parallelTangle η μ).state⟩ : StatedTangle bigon.punctured) = parallelTangle η ν := by
      intro ν
      refine congrArg (StatedTangle.mk _) (funext ?_)
      rintro ⟨i, b⟩
      cases b
      · exact (extend_apply' _ _ _ fun ⟨j, hj⟩ => Bool.noConfusion (congrArg Prod.snd hj)).trans
          rfl
      · exact Injective.extend_apply (fun a b h => congrArg Prod.fst h) _ _ i
    have hεν : ∀ ν : Fin m → ℤˣ, ε (mk _ u ⟨(parallelTangle η μ).toTangle,
        Function.extend (fun i => ((i, true) : (parallelTangle η μ).End)) ν
          (parallelTangle η μ).state⟩) = if η = ν then 1 else 0 := fun ν => by
      rw [hν]
      exact apply_parallelArcs (counit_arc hφ) η ν
    refine (Finset.sum_eq_single η (fun ν _ hν' => ?_) fun h => (h (Finset.mem_univ η)).elim).trans
      (by rw [hεν, if_pos rfl, one_smul]; rfl)
    rw [hεν, if_neg hν'.symm, zero_smul]
  exact ((hΨ T).symm.trans (DFunLike.congr_fun hid _)).symm.trans (key T p hp hr)

/-- The half turn exchanges the two sequences of signs of parallel arcs. -/
lemma halfTurnHom_parallelArcs : ∀ {n : ℕ} (η μ : Fin n → ℤˣ),
    halfTurnHom u (parallelArcs u η μ) = parallelArcs u μ η
  | 0, η, μ => by rw [parallelArcs_zero, parallelArcs_zero, map_one]
  | n + 1, η, μ => by
    rw [← Fin.snoc_init_self η, ← Fin.snoc_init_self μ, parallelArcs_snoc, parallelArcs_snoc,
      map_mul, halfTurnHom_arc, halfTurnHom_parallelArcs]

/-- Every stated tangle is recovered from the counit at its left edge. -/
theorem mk_eq_sum_leftEnds (hφ : ∀ ν μ, φ (arc u ν μ) = standardEntry (u ^ 4) ν μ)
    (T : StatedTangle bigon.punctured) {n : ℕ} (p : Fin n → T.End)
    (hp : StrictMono fun k => (T.endPoint (p k)).height)
    (hr : ∀ e, e ∈ range p ↔ (stripInv (T.endPoint e).proj.1).1 = 0) :
    mk bigon.puncturedOrientation u T = ∑ ν : Fin n → ℤˣ,
      CoordinateSL2.counit (φ (mk _ u ⟨T.toTangle, Function.extend p ν T.state⟩)) •
        parallelArcs u (T.state ∘ p) ν := by
  have htwice : (halfTurnHom u).comp (halfTurnHom u) = AlgHom.id R (BigonSkeinAlgebra u) :=
    algHom_ext_arc hφ fun ν μ => by simp [halfTurnHom_arc]
  have hcounit : (CoordinateSL2.counit.comp φ.toAlgHom).comp (halfTurnHom u) =
      (CoordinateSL2.counit.comp φ.toAlgHom : BigonSkeinAlgebra u →ₐ[R] R) :=
    algHom_ext_arc hφ fun ν μ => by simp [halfTurnHom_arc, counit_arc hφ, eq_comm]
  have hedge : ∀ x : bigon.punctured,
      (stripInv (halfTurnDiffeo x)).1 = 1 - (stripInv x).1 := fun x => by
    conv_lhs => rw [← stripPoint_stripInv x, halfTurnDiffeo_stripPoint (stripInv_mem x)]
    rw [stripInv_stripPoint ⟨sub_nonneg.2 (stripInv_mem x).2, by linarith [(stripInv_mem x).1]⟩]
  have hT : ∀ α : StatedTangle bigon.punctured, halfTurnHom u (mk _ u α) =
      mk _ u (α.map halfTurnDiffeo) := fun α => mapHom_mk _ _ α
  have h := congrArg (halfTurnHom u)
    (mk_eq_sum_rightEnds hφ (T.map halfTurnDiffeo) p hp fun e => by
      show e ∈ range p ↔ (stripInv (halfTurnDiffeo (T.endPoint e).proj.1)).1 = 1
      exact (hr e).trans (by rw [hedge, sub_eq_self]))
  rw [← hT, ← AlgHom.comp_apply, htwice, AlgHom.id_apply, map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_smul, halfTurnHom_parallelArcs]
  congr 1
  exact (congrArg (fun x => CoordinateSL2.counit (φ x))
    (hT ⟨T.toTangle, Function.extend p ν T.state⟩).symm).trans (DFunLike.congr_fun hcounit _)

end Canon.Skein.BigonSkeinAlgebra

end
