/-
Induction along sheets of two opposite classes in any three-manifold.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.Chains.Descent
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.DiscClasses

/-!
# The descent along sheets of two opposite classes

The class along which chains of stages get shorter can be reversed: it is still not null on the
edge of any core.  So a taut piece with a chain of stages has two good sheets, whose classes are
opposite on the edge, such that chains get shorter in the children of both.  Hence a property of
pieces holds as soon as it holds of the pieces without stages and passes back from the children of
two such sheets.  This is the form of the induction used to recognise products.

## Main results

* `FarFloer.Sutured.exists_opposite_descending_sheets`
* `FarFloer.Sutured.property_of_oppositeDescent`
-/

noncomputable section

open Set Metric Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FarFloer.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N] {P : Piece N}

/-- A taut piece with a chain of stages and discs retreating into it has two good sheets with
reaching rims, classes that are not zero and opposite on the edge, such that both families of
children are taut, keep discs retreating and have shorter chains. -/
theorem exists_opposite_descending_sheets (O : ManifoldOrientation (𝓡 3) N) (hP : P.IsTaut)
    (hE : P.HasEdgeSutures) (hf : P.filled = ∅) (hr : Chartwise.DiscsRetreat univ P.side)
    (hne : P.side ≠ univ) {n : ℕ} (hch : P.HasChain n) :
    ∃ φ ψ, IsGoodSheet P φ ∧ IsGoodSheet P ψ ∧ P.HasReachingRim φ ∧ P.HasReachingRim ψ ∧
      ¬ IsNullSheet P φ ∧ ¬ IsNullSheet P ψ ∧
      HasLiftOn (fun x => sheetClass φ x * sheetClass ψ x) P.edge ∧
      ∀ Q, P.IsChild φ Q ∨ P.IsChild ψ Q → Q.IsTaut ∧ Q.HasEdgeSutures ∧ Q.filled = ∅ ∧
        Chartwise.DiscsRetreat univ Q.side ∧ Q.side ≠ univ ∧
        ∀ k, Q.HasChain k → P.HasChain (k + 1) := by
  classical
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hN := isOrientableManifold_of_manifoldOrientation O
  obtain ⟨s, gs, hs, hsP⟩ := hch
  obtain ⟨ι, c, hc, hext, hedge, hpush⟩ :=
    P.isCompactSide.hasCores hP.spheresBoundBalls hr hne
  obtain ⟨i₀, -⟩ := hpush s gs n (fun _ => 1) hs hsP continuousOn_const
    ⟨fun _ => 0, continuousOn_const, fun x _ => Circle.exp_zero⟩
  choose gi hgi hgno using fun i => (hc i).1.isCompactSide.exists_circleMap_no_lift_edge O
    (hc i).1.isConnected (hc i).1.nonempty_edge (hc i).1.not_sphere
  obtain ⟨G, hG, hGlift⟩ := hext gi hgi
  -- a map with the lifts of the class has none on the edge of a core
  have hnocore : ∀ ψ : N → Circle, ContinuousOn ψ P.side →
      HasLiftOn (fun x => ψ x / G x) P.edge → ∀ i, ¬ HasLiftOn ψ {x | c i x = 0} :=
    fun ψ hψ hl i hli => hgno i <| by
      obtain ⟨a, ha, hag⟩ := hedge _ (hψ.div' hG) hl i
      obtain ⟨b, hb, hbg⟩ := (hGlift i).mono fun x (hx : c i x = 0) => show 0 ≤ c i x from hx.ge
      obtain ⟨θ, hθ, hθg⟩ := hli
      refine ⟨fun x => θ x - a x - b x, (hθ.sub ha).sub hb, fun x hx => ?_⟩
      simp only [Circle.exp_sub, hθg x hx, hag x hx, hbg x hx, Pi.div_apply, div_div_cancel]
  -- the piece is no ball
  have hns : ∀ x ∈ P.edge, IsEmpty (connectedComponentIn P.edge x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun x hx => ⟨fun q => by
    obtain ⟨δ, hδ, hp⟩ := P.isCompactSide.exists_push
    obtain ⟨s', g', hs', hs'P, -⟩ := (hp δ hδ.le le_rfl).exists_chain hs hsP
      (φ := fun _ => 1) continuousOn_const
      ⟨fun _ => 0, continuousOn_const, fun x _ => Circle.exp_zero⟩
    exact hs'.not_subset_ball P.isCompactSide P.isConnected hP.spheresBoundBalls hx ⟨q⟩
      fun y hy => hδ.trans (hs'P hy)⟩
  obtain ⟨x₀, hx₀⟩ : P.edge.Nonempty :=
    P.isCompactSide.nonempty_edge P.isConnected.nonempty hne
  have hsne : P.sutures.Nonempty := (hE x₀ hx₀).mono inter_subset_right
  -- a descending sheet for every class that lives on the edges of the cores
  have key : ∀ H : N → Circle, ContinuousOn H P.side →
      (∀ ψ : N → Circle, ContinuousOn ψ P.side →
        HasLiftOn (fun x => ψ x / H x) P.edge → ∀ i, ¬ HasLiftOn ψ {x | c i x = 0}) →
      ∃ φ, IsGoodSheet P φ ∧ P.HasReachingRim φ ∧ ¬ IsNullSheet P φ ∧
        HasLiftOn (fun x => sheetClass φ x / H x) P.edge ∧
        ∀ Q, P.IsChild φ Q → Q.IsTaut ∧ Q.HasEdgeSutures ∧ Q.filled = ∅ ∧
          Chartwise.DiscsRetreat univ Q.side ∧ Q.side ≠ univ ∧
          ∀ k, Q.HasChain k → P.HasChain (k + 1) := by
    intro H hH hno
    have hHE : ¬ HasLiftOn H P.edge := fun hl => hno 1 continuousOn_const
      ((hl.zpow (-1)).congr fun x _ => by simp) i₀
      ⟨fun _ => 0, continuousOn_const, fun x _ => Circle.exp_zero⟩
    obtain ⟨φ, hgood, -, -, hreach, ⟨L, hL, hLH⟩, hchild⟩ :=
      Piece.exists_isGoodSheet_of_not_hasLiftOn_edge O hP hE hsne
        (Piece.not_hasFilledSphere_of_isEmpty_sphere hN hf hns)
        (Piece.noTrivialCircle_sutures_of_isEmpty_sphere hN hP hns) hH
        ⟨fun _ => 0, continuousOn_const, by simp [hf]⟩ hHE
    have hψc := hgood.1.continuousOn_sheetClass
    have hlE : HasLiftOn (fun x => sheetClass φ x / H x) P.edge :=
      ⟨L, hL, fun x hx => Subtype.ext <| by
        rw [Circle.coe_div, coe_sheetClass (hgood.1.norm_eq_one x (Piece.edge_subset_side hx)),
          hLH x hx, mul_div_cancel_left₀ _ (Circle.coe_ne_zero _)]⟩
    refine ⟨φ, hgood, hreach, fun hnull => hno _ hψc hlE i₀
      (((hgood.1.isNullSheet_iff.1 hnull).mono fun x hx => (hc i₀).2
        (show 0 ≤ c i₀ x from Eq.ge hx))),
      hlE, fun Q hQ => ?_⟩
    obtain ⟨hQt, hQE⟩ := hchild Q hQ
    have hu : ∀ Q', P.IsChild φ Q' → Q'.side ≠ univ ∧ Q'.sutures.Nonempty ∧ Q'.side ⊆ P.side := by
      rintro Q' ⟨ε, hε⟩
      have hu' : Q'.side ≠ univ := fun hu => by
        obtain ⟨hpos, -⟩ := hε.side_subset (hu ▸ mem_univ x₀)
        exact (show 0 < P.height x₀ from hpos).ne' hx₀
      obtain ⟨y, hy⟩ := Q'.isCompactSide.nonempty_edge Q'.isConnected.nonempty hu'
      exact ⟨hu', ((hchild Q' ⟨ε, hε⟩).2 y hy).mono inter_subset_right,
        fun x hx => le_of_lt (show 0 < P.height x from (hε.side_subset hx).1)⟩
    obtain ⟨hQu, -, hsubP⟩ := hu Q hQ
    have hinj := hgood.1.injective_fundamentalGroup_sheet hN hP hsne hgood.2.2.1
      (fun Q' hQ' => (hchild Q' hQ').1) fun Q' hQ' => (hu Q' hQ').2.1
    refine ⟨hQt, hQE, hQ.filled_eq_empty hf,
      hr.trans (Piece.IsChild.discsRetreat hgood.1 hinj hQ) hsubP, hQu, ?_⟩
    rintro k ⟨t, gt, ht, htQ⟩
    have hlQ : HasLiftOn (sheetClass φ) Q.side := hgood.1.hasLiftOn_sheetClass.mono fun x hx => by
      obtain ⟨ε, hε⟩ := hQ
      exact ⟨hsubP hx, (hε.side_subset hx).2⟩
    obtain ⟨i, t', gt', ht', ht'i, hl'⟩ :=
      hpush t gt k _ ht (htQ.trans hsubP) hψc (hlQ.mono htQ)
    obtain ⟨u, gu, hu, hu0⟩ := ht'.exists_cons (hc i).1 ht'i (hψc.mono (hc i).2) hl'
      (hno _ hψc hlE i)
    exact ⟨u, gu, hu, hu0 ▸ (hc i).2⟩
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := key G hG hnocore
  obtain ⟨ψ, k1, k2, k3, k4, k5⟩ := key (fun x => (G x)⁻¹) hG.inv fun χ hχ hl i hli =>
    hnocore (fun x => (χ x)⁻¹) hχ.inv ((hl.zpow (-1)).congr fun x _ => by
      simp [div_eq_mul_inv, mul_comm]) i ((hli.zpow (-1)).congr fun x _ => by simp)
  exact ⟨φ, ψ, h1, k1, h2, k2, h3, k3, (h4.mul k4).congr fun x _ => by
    simp [div_eq_mul_inv, mul_assoc], fun Q hQ => hQ.elim (h5 Q) (k5 Q)⟩

/-- **The induction with opposite classes.** In an oriented connected manifold what holds for the
taut pieces with sutures on every component of the edge, none to fill, discs retreating into them
and no stage inside, and passes back from the children of two good sheets whose classes are not
zero and opposite on the edge, holds for all such pieces with bounded chains of stages. -/
theorem property_of_oppositeDescent (O : ManifoldOrientation (𝓡 3) N) {C : Piece N → Prop}
    (base : ∀ P : Piece N, P.IsTaut → P.HasEdgeSutures → P.filled = ∅ → P.side ≠ univ →
      Chartwise.DiscsRetreat univ P.side → (∀ n, ¬ P.HasChain n) → C P)
    (step : ∀ (P : Piece N) (φ ψ : N → ℂ), P.IsTaut → P.HasEdgeSutures → P.filled = ∅ →
      IsGoodSheet P φ → IsGoodSheet P ψ → P.HasReachingRim φ → P.HasReachingRim ψ →
      ¬ IsNullSheet P φ → ¬ IsNullSheet P ψ →
      HasLiftOn (fun x => sheetClass φ x * sheetClass ψ x) P.edge →
      (∀ Q, P.IsChild φ Q ∨ P.IsChild ψ Q → Q.IsTaut ∧ Q.sutures.Nonempty ∧ C Q) → C P)
    (hP : P.IsTaut) (hE : P.HasEdgeSutures) (hf : P.filled = ∅) (hne : P.side ≠ univ)
    (hr : Chartwise.DiscsRetreat univ P.side) (hL : ∃ L, ∀ n, P.HasChain n → n ≤ L) : C P := by
  obtain ⟨L, hL⟩ := hL
  suffices H : ∀ (m : ℕ) (P : Piece N), P.IsTaut → P.HasEdgeSutures → P.filled = ∅ →
      P.side ≠ univ → Chartwise.DiscsRetreat univ P.side → (∀ n, P.HasChain n → n < m) → C P from
    H (L + 1) P hP hE hf hne hr fun n hn => Nat.lt_succ_of_le (hL n hn)
  intro m
  induction m with
  | zero =>
    exact fun P hP hE hf hne hr hm =>
      base P hP hE hf hne hr fun n hn => (Nat.not_lt_zero n) (hm n hn)
  | succ m ih =>
    intro P hP hE hf hne hr hm
    by_cases hch : ∃ n, P.HasChain n
    · obtain ⟨n, hn⟩ := hch
      obtain ⟨φ, ψ, h1, h2, h3, h4, h5, h6, h7, hchild⟩ :=
        exists_opposite_descending_sheets O hP hE hf hr hne hn
      refine step P φ ψ hP hE hf h1 h2 h3 h4 h5 h6 h7 fun Q hQ => ?_
      obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hchild Q hQ
      obtain ⟨y, hy⟩ := Q.isCompactSide.nonempty_edge Q.isConnected.nonempty k5
      exact ⟨k1, (k2 y hy).mono inter_subset_right,
        ih Q k1 k2 k3 k5 k4 fun k hk => Nat.lt_of_succ_lt_succ (hm _ (k6 k hk))⟩
    · exact base P hP hE hf hne hr (not_exists.1 hch)

end FarFloer.Sutured
