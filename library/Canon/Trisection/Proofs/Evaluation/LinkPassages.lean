/-
The weighted value of a link from its passages at the double points.
-/
import Canon.Bridge.Proofs.Hennings.HeightExists
import Canon.Trisection.Proofs.Evaluation.LinkValue

/-!
# Values from passages

The double points of a link in general position are given by their two passages, with parameters
in one period of each component.  The weighted value of the link is the bead value of the lists of
the passages in the order of the parameters.

## Main results

* `HandleCalculus.gaussValue_map_equiv`: renamed crossings keep the value.
* `HandleCalculus.weightedValue_eq_gaussValue_passages`: the value from the passages.
-/

noncomputable section

open CategoryTheory MonoidalCategory Finset
open scoped TensorProduct

namespace HandleCalculus

open Canon Canon.BeadCalculus.Sweep Canon.Link.HeightEvents

universe u v

/-- Renamed crossings keep the bead value. -/
theorem gaussValue_map_equiv {k : Type u} [CommRing k] {A : Type v} [Ring A] [HopfAlgebra k A]
    {J C C' I : Type*} [Fintype J] [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']
    [Fintype I] (e : C ≃ C') (ρ : J → A × A) (ε : C' → Bool) (L : I → List (C × Bool))
    (μ : I → A →ₗ[k] k) :
    gaussValue ρ (ε ∘ e) L μ =
      gaussValue ρ ε (fun i => (L i).map (Prod.map e _root_.id)) μ := by
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl J)) _ _ fun f => ?_
  refine Finset.prod_congr rfl fun i _ => congrArg (μ i) ?_
  simp only [gaussWord, List.map_map]
  refine congrArg (fun l : List A => l.reverse.prod) (List.map_congr_left fun p _ => ?_)
  simp [gaussBead]

variable {M : Canon.Link}

/-- A strictly sorted list is determined by its members. -/
theorem eq_of_pairwise_lt {α : Type*} (f : α → ℝ) {l l' : List α}
    (h : l.Pairwise fun x y => f x < f y) (h' : l'.Pairwise fun x y => f x < f y)
    (hmem : ∀ x, x ∈ l ↔ x ∈ l') : l = l' :=
  (List.perm_ext_iff_of_nodup (h.imp fun hxy e => (ne_of_lt hxy) (congrArg f e))
    (h'.imp fun hxy e => (ne_of_lt hxy) (congrArg f e))).2 hmem |>.eq_of_pairwise
    (fun _ _ _ _ hab hba => absurd (lt_trans hab hba) (lt_irrefl _)) h h'

/-- The value of a link in general position with weighted representations on its components is
the bead value of the lists of its passages, ordered along the components within a period. -/
theorem weightedValue_eq_gaussValue_passages {k : Type u} [Field k] {A : Type v} [Ring A]
    [HopfAlgebra k A] {R : A ⊗[k] A} {v₀ : A} (hv : Hopf.IsRibbonElement k R v₀)
    (hθ : letI : BraidedCategory (Hopf.FDRep k A) := (Hopf.FDRep.ribbonCategory hv).1.1
      TensorCat.IsRibbon (Hopf.FDRep.ribbonCategory hv).1.2)
    (hb : Canon.balancedElement hv.toOther = 1)
    (hS : ∀ x : A, HopfAlgebra.antipode k (HopfAlgebra.antipode k x) = x)
    [Canon.HasScalarEnd_o k (𝟙_ (Hopf.FDRep k A))]
    {J : Type*} [Fintype J] (ρ : J → A × A) (hρ : ∑ j, (ρ j).1 ⊗ₜ[k] (ρ j).2 = R)
    (hK : M.IsHeightGeneric) {C : Type*} [Fintype C] [DecidableEq C]
    (pass : C × Bool → Fin M.numComponents × ℝ) (hinj : Function.Injective pass)
    (r : Fin M.numComponents → ℝ)
    (hwin : ∀ x, (pass x).2 ∈ Set.Ioc (r (pass x).1) (r (pass x).1 + 1))
    (hdouble : ∀ i, ∀ t ∈ Set.Ioc (r i) (r i + 1),
      (M.IsDoublePoint (i, t) ↔ ∃ x, pass x = (i, t)))
    (hmeet : ∀ c, M.shadow (pass (c, true)).1 (pass (c, true)).2 =
      M.shadow (pass (c, false)).1 (pass (c, false)).2)
    (hover : ∀ c, M.curve (pass (c, false)).1 (pass (c, false)).2 2 <
      M.curve (pass (c, true)).1 (pass (c, true)).2 2)
    (L : Fin M.numComponents → List (C × Bool))
    (hsort : ∀ i, (L i).Pairwise fun x y => (pass x).2 < (pass y).2)
    (hL : ∀ i x, x ∈ L i ↔ (pass x).1 = i)
    (ε : C → Bool)
    (hε : ∀ c, ε c = decide (0 < Canon.Link.planeCross
      (deriv (M.shadow (pass (c, true)).1) (pass (c, true)).2)
      (deriv (M.shadow (pass (c, false)).1) (pass (c, false)).2)))
    {ι : Type*} [Fintype ι] (col : ι → Hopf.FDRep k A) (w : Fin M.numComponents → ι → k) :
    (letI : BraidedCategory (Hopf.FDRep k A) := (Hopf.FDRep.ribbonCategory hv).1.1
    letI := TensorCat.toOtherRibbonCategory _ hθ
    RibbonValue.weightedValue k (M.blackboard hK.isGeneric.immersed) col w) =
      gaussValue ρ ε L fun i =>
        ∑ a, w i a • (LinearMap.trace k (col a).V ∘ₗ (col a).ρ.toLinearMap) := by
  classical
  have hfin : ∀ i, {t ∈ Set.Ioc (r i) (r i + 1) | M.IsDoublePoint (i, t)}.Finite := fun i =>
    (Set.finite_range fun x => (pass x).2).subset fun t ht => by
      obtain ⟨x, hx⟩ := (hdouble i t ht.1).1 ht.2
      exact ⟨x, congrArg Prod.snd hx⟩
  obtain ⟨N, E, hN, hmono, hwinE⟩ := Canon.Link.exists_heightEvents hK r hfin
  have huniq : ∀ {i : Fin M.numComponents} {s t : ℝ}, s ∈ Set.Ioc (r i) (r i + 1) →
      t ∈ Set.Ioc (r i) (r i + 1) → (∃ z : ℤ, s = t + z) → s = t := by
    rintro i s t hs ht ⟨z, rfl⟩
    have h1 : ((-1 : ℤ) : ℝ) < z := by push_cast; linarith [hs.1, ht.2]
    have h2 : (z : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hs.2, ht.1]
    rw [Int.cast_lt] at h1 h2
    obtain rfl : z = 0 := by omega
    simp
  have hdp : ∀ x, M.IsDoublePoint (pass x) := fun x => (hdouble _ _ (hwin x)).2 ⟨x, rfl⟩
  have hev : ∀ x, ∃ e : Ev N, (e.1, E.time e) = pass x := fun x => by
    obtain ⟨e, he, hz⟩ := E.exists_time (pass x).1 (pass x).2 (.inl (hdp x))
    have h := hwinE e
    rw [he] at h
    exact ⟨e, Prod.ext he (huniq (hwin x) h hz).symm⟩
  choose ev hev using hev
  have hev_inj : Function.Injective ev := fun x y hxy =>
    hinj (by rw [← hev x, ← hev y, hxy])
  have hpt : ∀ x, E.point (ev x) = M.shadow (pass x).1 (pass x).2 := fun x => by
    show M.shadow (ev x).1 (E.time (ev x)) = _
    rw [← hev x]
  have hmeet' : ∀ c, E.point (ev (c, true)) = E.point (ev (c, false)) := fun c => by
    rw [hpt, hpt, hmeet]
  have hsame : ∀ x y : C × Bool, E.point (ev x) = E.point (ev y) → x.1 = y.1 := by
    intro x y hxy
    by_contra hne
    have h1 : ev (x.1, !x.2) ≠ ev x := fun h => by simpa [Prod.ext_iff] using hev_inj h
    have h2 : E.point (ev (x.1, !x.2)) = E.point (ev x) := by
      obtain ⟨c, o⟩ := x
      cases o
      exacts [hmeet' c, (hmeet' c).symm]
    rcases E.eq_or_eq_of_point_eq hK h1 h2 hxy.symm with h | h <;>
      exact hne (congrArg Prod.fst (hev_inj h)).symm
  have hover' : ∀ x, E.over (ev x) = x.2 := by
    rintro ⟨c, o⟩
    have h1 : ev (c, false) ≠ ev (c, true) := fun h => by simpa using hev_inj h
    obtain ⟨hov, hov'⟩ := E.over_eq hK h1 (hmeet' c).symm
    have ht : E.over (ev (c, true)) = true := hov.2 (by
      have := hover c
      rw [← hev (c, true), ← hev (c, false)] at this
      exact this)
    cases o
    · rw [hov', ht]; rfl
    · exact ht
  let e := (Fintype.equivFin C).symm
  let cr : Fin (Fintype.card C) → ℝ × ℝ := fun c => E.point (ev (e c, true))
  have hcinj : Function.Injective cr := fun c c' h => e.injective (hsame _ _ h)
  have hcr : ∀ p, (∃ c, cr c = p) ↔ ∃ q, E.point q = p ∧ M.IsDoublePoint (q.1, E.time q) := by
    intro p
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨ev (e c, true), rfl, by rw [hev]; exact hdp _⟩
    · rintro ⟨q, rfl, hq⟩
      obtain ⟨x, hx⟩ := (hdouble _ _ (hwinE q)).1 hq
      refine ⟨e.symm x.1, ?_⟩
      show E.point (ev (e (e.symm x.1), true)) = E.point q
      rw [Equiv.apply_symm_apply, show E.point q = E.point (ev x) by rw [hpt, hx]; rfl]
      obtain ⟨c, o⟩ := x
      cases o
      exacts [hmeet' c, rfl]
  have hkind : ∀ q x, (E.picture cr).kind q = some x ↔ q = ev (e x.1, x.2) := by
    rintro q ⟨c, o⟩
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := E.point_of_kind h
      have hq : M.IsDoublePoint (q.1, E.time q) := by
        by_contra hq
        rw [(E.kind_eq_none_iff hcr q).2 hq] at h
        cases h
      obtain ⟨y, hy⟩ := (hdouble _ _ (hwinE q)).1 hq
      have hqy : q = ev y :=
        E.time_inj q (ev y) (by rw [← hev y, Prod.ext_iff] at hy; exact hy.1.symm)
          ⟨0, by rw [← hev y, Prod.ext_iff] at hy; simpa using hy.2.symm⟩
      subst hqy
      have := hsame _ _ h1
      rw [hover' y] at h2
      exact congrArg ev (Prod.ext this.symm h2.symm)
    · rintro rfl
      show (if h : ∃ c', cr c' = E.point (ev (e c, o)) then some (h.choose, E.over _) else none) = _
      have hc : ∃ c', cr c' = E.point (ev (e c, o)) :=
        ⟨c, by cases o; exacts [hmeet' _, rfl]⟩
      rw [dif_pos hc, hover']
      exact congrArg some (Prod.ext (e.injective (hsame _ _ hc.choose_spec)) rfl)
  have hlist : ∀ i, (curvePassages (E.picture cr) i).map (Prod.map e _root_.id) = L i := by
    intro i
    refine eq_of_pairwise_lt (fun x => (pass x).2) ?_ (hsort i) fun x => ?_
    · rw [curvePassages, List.pairwise_map]
      refine List.Pairwise.filterMap _ (fun q q' hqq x hx y hy => ?_)
        (List.pairwise_lt_finRange (N i))
      have hx' := congrArg (fun z => (z.1, E.time z)) ((hkind _ _).1 hx)
      have hy' := congrArg (fun z => (z.1, E.time z)) ((hkind _ _).1 hy)
      rw [hev] at hx' hy'
      show (pass (e x.1, x.2)).2 < (pass (e y.1, y.2)).2
      rw [← hx', ← hy']
      exact hmono i hqq
    · rw [hL, List.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨q, -, hq⟩ := List.mem_filterMap.1 hy
        have h := (hkind _ _).1 hq
        show (pass (e y.1, y.2)).1 = i
        rw [← hev, ← h]
      · intro hi
        refine ⟨(e.symm x.1, x.2), List.mem_filterMap.2 ?_, by simp⟩
        subst hi
        have h1 : (ev x).1 = (pass x).1 := by rw [← hev x]
        refine ⟨Fin.cast (congrArg N h1) (ev x).2, List.mem_finRange _, (hkind _ _).2 ?_⟩
        rw [Equiv.apply_symm_apply]
        exact Sigma.ext h1.symm ((Fin.heq_ext_iff (congrArg N h1.symm)).2 rfl)
  rw [weightedValue_eq_gaussValue E hv hθ hb hS ρ hρ hK hcinj hcr hN (ε ∘ e)
    (fun p q c hp hq => ?_) col w, gaussValue_map_equiv e, funext hlist]
  rw [(hkind _ _).1 hp, (hkind _ _).1 hq, Function.comp_apply, hε, ← hev, ← hev]

end HandleCalculus

end
