import Canon.Topology.Knot.Polynomial.Existence.Skein
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open Set

namespace Khovanov.PlaneDiagram

variable {D D' : PlaneDiagram}

section Unoriented

variable (f : Pass D ≃ Pass D') (rev : Pass D → Bool) (hrev : ∀ p, rev (succ D p) = rev p)
  (hover : ∀ p, (f p).over = p.over) (hpart : ∀ p, f (partner D p) = partner D' (f p))
  (hε : ∀ p, ε (f p).cross = if rev p = rev (partner D p) then ε p.cross else -ε p.cross)
  (hfw : ∀ p, rev p = false → f (succ D p) = succ D' (f p))
  (hbw : ∀ p, rev p = true → f p = succ D' (f (succ D p)))

/-- The germ map twisted by the reversal. -/
noncomputable def twist (g : Pass D × Bool) : Pass D' × Bool := (f g.1, xor g.2 (rev g.1))

include hrev hfw hbw in
lemma germα_twist (g : Pass D × Bool) : germα (twist f rev g) = twist f rev (germα g) := by
  obtain ⟨p, _ | _⟩ := g
  · have hr : rev ((succ D).symm p) = rev p := by
      rw [← hrev, Equiv.apply_symm_apply]
    cases h : rev p
    · have : f ((succ D).symm p) = (succ D').symm (f p) := by
        rw [Equiv.eq_symm_apply, ← hfw _ (hr.trans h), Equiv.apply_symm_apply]
      simp [germα, twist, h, hr, this]
    · have := hbw _ (hr.trans h)
      rw [Equiv.apply_symm_apply] at this
      simp [germα, twist, h, hr, this]
  · cases h : rev p
    · simp [germα, twist, h, hrev, hfw p h]
    · have : (succ D').symm (f p) = f (succ D p) := by
        rw [Equiv.symm_apply_eq]; exact hbw p h
      simp [germα, twist, h, hrev, this]

/-- The turn at a crossing: `2` exactly when the under strand is reversed. -/
noncomputable def revTurn (x : D.crossings) : ZMod 4 := if rev (underPass x) then 2 else 0

include hover hpart hε in
lemma leg_twist (x : D.crossings) (k : ZMod 4) :
    leg (transferCross f hover x) (k + revTurn rev x) = twist f rev (leg x k) := by
  have ho := overPass_transferCross f hover x
  have hu := underPass_transferCross f hover hpart x
  have he : ε (transferCross f hover x) =
      if rev (overPass x) = rev (underPass x) then ε x else -ε x := by
    rw [transferCross_apply, hε, underPass, cross_overPass]
  have h32 : (3 : ZMod 4) + 2 = 1 := by decide
  have h22 : (2 : ZMod 4) + 2 = 0 := by decide
  have h12 : (1 : ZMod 4) + 2 = 3 := by decide
  rcases Int.units_eq_one_or (ε x) with hx | hx <;>
  rcases zmod4_cases k with rfl | rfl | rfl | rfl <;>
  cases h1 : rev (underPass x) <;> cases h2 : rev (overPass x) <;>
  simp [revTurn, twist, h1, h2, he, hx, ho, hu, h32, h22, h12]

include hrev hover hpart hε hfw hbw in
lemma α_twist (c : D.crossings) (k : ZMod 4) :
    (code D').α (transferCross f hover c, k + revTurn rev c) =
      (transferCross f hover ((code D).α (c, k)).1,
        ((code D).α (c, k)).2 + revTurn rev ((code D).α (c, k)).1) := by
  have hl (d : D.crossings × ZMod 4) : legEquiv D' (transferCross f hover d.1,
      d.2 + revTurn rev d.1) = twist f rev (legEquiv D d) :=
    leg_twist f rev hover hpart hε d.1 d.2
  change (legEquiv D').symm (germα (legEquiv D' (transferCross f hover c, k + _))) = _
  rw [Equiv.symm_apply_eq, hl (c, k), germα_twist f rev hrev hfw hbw]
  have := hl ((legEquiv D).symm (germα (legEquiv D (c, k))))
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

include hrev hover hpart hε hfw hbw in
/-- A bijection of passes commuting with `partner`, keeping over, and carrying `succ` to `succ`
on the passes with `rev` false and to its inverse on those with `rev` true (`rev` constant along
`succ`), the signs changing exactly at crossings of a reversed and a kept strand, with equal
numbers of free circles, gives an isomorphism of the codes. -/
theorem nonempty_iso_of_pass_equiv (hfree : freeCount D = freeCount D') :
    Nonempty (Code.LinkCode.Iso (code D) (code D')) :=
  ⟨{ e := transferCross f hover
     r := revTurn rev
     r_even := fun c => by unfold revTurn; split_ifs <;> simp
     comm := fun c i => α_twist f rev hrev hover hpart hε hfw hbw c i
     free_eq := hfree }⟩

include hrev hover hpart hε hfw hbw in
/-- `nonempty_iso_of_pass_equiv`, with the crossing bijection `transferCross`. -/
theorem exists_iso_of_pass_equiv (hfree : freeCount D = freeCount D') :
    ∃ φ : Code.LinkCode.Iso (code D) (code D'), ∀ c, φ.e c = transferCross f hover c :=
  ⟨{ e := transferCross f hover
     r := revTurn rev
     r_even := fun c => by unfold revTurn; split_ifs <;> simp
     comm := fun c i => α_twist f rev hrev hover hpart hε hfw hbw c i
     free_eq := hfree }, fun _ => rfl⟩

end Unoriented

end Khovanov.PlaneDiagram

open Set

namespace Khovanov.SameLink

open PlaneDiagram

variable {D D' : PlaneDiagram}

lemma crossings_subset (hL : (⋃ i, range (D.toFun i)) = ⋃ i, range (D'.toFun i)) :
    D.crossings ⊆ D'.crossings := by
  rintro x ⟨i, j, s, t, h1, h2, hne⟩
  have m1 : D.toFun i s ∈ ⋃ k, range (D'.toFun k) := hL ▸ mem_iUnion.2 ⟨i, s, rfl⟩
  have m2 : D.toFun j t ∈ ⋃ k, range (D'.toFun k) := hL ▸ mem_iUnion.2 ⟨j, t, rfl⟩
  obtain ⟨i', s', e1⟩ := mem_iUnion.1 m1
  obtain ⟨j', t', e2⟩ := mem_iUnion.1 m2
  exact ⟨i', j', s', t', by rw [e1, h1], by rw [e2, h2], by rw [e1, e2]; exact hne⟩

/-- The same link gives the same crossings. -/
lemma crossings_eq (hL : (⋃ i, range (D.toFun i)) = ⋃ i, range (D'.toFun i)) :
    D.crossings = D'.crossings :=
  (crossings_subset hL).antisymm (crossings_subset hL.symm)

lemma exists_pass_pt (hL : (⋃ i, range (D.toFun i)) = ⋃ i, range (D'.toFun i)) (p : Pass D) :
    ∃ q : Pass D', q.pt = p.pt := by
  have m : p.pt ∈ ⋃ k, range (D'.toFun k) := hL ▸ mem_iUnion.2 ⟨p.comp, p.t, rfl⟩
  obtain ⟨j, u, e⟩ := mem_iUnion.1 m
  have hx : (D'.toFun j u).1 ∈ D'.crossings := by
    rw [← crossings_eq hL, e]; exact p.2.2
  exact ⟨Pass.mk' j u hx, by rw [Pass.pt_mk', e]⟩

/-- The pass of `D'` at the point of a pass of `D`. -/
noncomputable def passMap (hL : (⋃ i, range (D.toFun i)) = ⋃ i, range (D'.toFun i))
    (p : Pass D) : Pass D' :=
  (exists_pass_pt hL p).choose

lemma pt_passMap (hL : (⋃ i, range (D.toFun i)) = ⋃ i, range (D'.toFun i)) (p : Pass D) :
    (passMap hL p).pt = p.pt :=
  (exists_pass_pt hL p).choose_spec

/-- Passes of diagrams of the same link correspond by their points. -/
noncomputable def passEquiv (hL : (⋃ i, range (D.toFun i)) = ⋃ i, range (D'.toFun i)) :
    Pass D ≃ Pass D' where
  toFun := passMap hL
  invFun := passMap hL.symm
  left_inv p := Pass.eq_of_pt_eq (by rw [pt_passMap, pt_passMap])
  right_inv p := Pass.eq_of_pt_eq (by rw [pt_passMap, pt_passMap])

lemma pt_passEquiv (hL : (⋃ i, range (D.toFun i)) = ⋃ i, range (D'.toFun i)) (p : Pass D) :
    (passEquiv hL p).pt = p.pt :=
  pt_passMap hL p

lemma passEquiv_partner (hL : (⋃ i, range (D.toFun i)) = ⋃ i, range (D'.toFun i))
    (p : Pass D) : passEquiv hL (partner D p) = partner D' (passEquiv hL p) := by
  apply eq_partner_of_cross_eq
  · rw [Pass.cross_eq_iff, pt_passEquiv, pt_passEquiv]
    exact Pass.cross_eq_iff.1 (cross_partner p)
  · exact fun h => partner_ne p ((passEquiv hL).injective h)

lemma passEquiv_over (hL : (⋃ i, range (D.toFun i)) = ⋃ i, range (D'.toFun i))
    (p : Pass D) : (passEquiv hL p).over = p.over := by
  unfold Pass.over
  rw [← passEquiv_partner, pt_passEquiv, pt_passEquiv]

variable (D) in
lemma isClosed_range (i : Fin D.n) : IsClosed (range (D.toFun i)) := by
  have : range (D.toFun i) = D.toFun i '' Icc 0 1 := by
    refine (image_subset_range _ _).antisymm' ?_
    rintro _ ⟨t, rfl⟩
    exact ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, Pass.toFun_fract i t⟩
  rw [this]
  exact (isCompact_Icc.image (D.smooth i).continuous).isClosed

lemma range_disjoint {D : PlaneDiagram} {j k : Fin D.n} (h : k ≠ j) :
    Disjoint (range (D.toFun j)) (range (D.toFun k)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  exact h (D.eq _ _ _ _ hv).1

/-- A component of `L` lies in one component of `L`, read on `D'`. -/
lemma exists_range_subset (hL : (⋃ i, range (D.toFun i)) = ⋃ i, range (D'.toFun i))
    (i : Fin D.n) : ∃ j, range (D.toFun i) ⊆ range (D'.toFun j) := by
  have m : D.toFun i 0 ∈ ⋃ k, range (D'.toFun k) := hL ▸ mem_iUnion.2 ⟨i, 0, rfl⟩
  obtain ⟨j, u, e⟩ := mem_iUnion.1 m
  refine ⟨j, ?_⟩
  set V := ⋃ k, ⋃ (_ : k ≠ j), range (D'.toFun k)
  have hV : IsClosed V := isClosed_iUnion_of_finite fun k =>
    isClosed_iUnion_of_finite fun _ => isClosed_range D' k
  have hdis : Disjoint (range (D'.toFun j)) V := by
    simp only [V, disjoint_iUnion_right]
    exact fun k hk => range_disjoint hk
  have hsub : range (D.toFun i) ⊆ range (D'.toFun j) ∪ V := by
    rintro x ⟨t, rfl⟩
    have : D.toFun i t ∈ ⋃ k, range (D'.toFun k) := hL ▸ mem_iUnion.2 ⟨i, t, rfl⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 this
    by_cases hkj : k = j
    · exact Or.inl (hkj ▸ hk)
    · exact Or.inr (mem_iUnion₂.2 ⟨k, hkj, hk⟩)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1
    (isConnected_range (D.smooth i).continuous).isPreconnected _ _ (isClosed_range D' j) hV
    hsub (by rw [hdis.inter_eq, inter_empty]) with h | h
  · exact h
  · exact absurd (h ⟨0, rfl⟩) (Set.disjoint_left.1 hdis ⟨u, e⟩)

lemma range_eq_of_subset {D : PlaneDiagram} {i i' : Fin D.n}
    (h : range (D.toFun i) ⊆ range (D.toFun i')) : i = i' := by
  obtain ⟨v, hv⟩ := h ⟨0, rfl⟩
  exact (D.eq _ _ _ _ hv).1.symm

/-- The component of `D'` with the same range. -/
lemma exists_range_eq (hL : (⋃ i, range (D.toFun i)) = ⋃ i, range (D'.toFun i))
    (i : Fin D.n) : ∃ j, range (D.toFun i) = range (D'.toFun j) := by
  obtain ⟨j, hj⟩ := exists_range_subset hL i
  obtain ⟨i', hi'⟩ := exists_range_subset hL.symm j
  have : i = i' := range_eq_of_subset (hj.trans hi')
  exact ⟨j, hj.antisymm (this ▸ hi')⟩

/-- The matching of components of diagrams of the same link. -/
noncomputable def compMap (hL : (⋃ i, range (D.toFun i)) = ⋃ i, range (D'.toFun i))
    (i : Fin D.n) : Fin D'.n :=
  (exists_range_eq hL i).choose

lemma range_compMap (hL : (⋃ i, range (D.toFun i)) = ⋃ i, range (D'.toFun i))
    (i : Fin D.n) : range (D.toFun i) = range (D'.toFun (compMap hL i)) :=
  (exists_range_eq hL i).choose_spec

/-- The matching of components as a bijection. -/
noncomputable def compEquiv (hL : (⋃ i, range (D.toFun i)) = ⋃ i, range (D'.toFun i)) :
    Fin D.n ≃ Fin D'.n where
  toFun := compMap hL
  invFun := compMap hL.symm
  left_inv i := range_eq_of_subset (by rw [← range_compMap, ← range_compMap])
  right_inv j := range_eq_of_subset (by rw [← range_compMap, ← range_compMap])

lemma comp_passEquiv (hL : (⋃ i, range (D.toFun i)) = ⋃ i, range (D'.toFun i))
    (p : Pass D) : (passEquiv hL p).comp = compEquiv hL p.comp := by
  have h1 : p.pt ∈ range (D'.toFun (compEquiv hL p.comp)) := by
    change _ ∈ range (D'.toFun (compMap hL p.comp))
    rw [← range_compMap]; exact ⟨p.t, rfl⟩
  obtain ⟨v, hv⟩ := h1
  rw [← pt_passEquiv hL p] at hv
  exact (D'.eq _ _ _ _ hv).1.symm

/-- Two diagrams whose components have the same union of images have the same number of
free circles. -/
lemma freeCount_eq (hL : (⋃ i, range (D.toFun i)) = ⋃ i, range (D'.toFun i)) :
    freeCount D = freeCount D' :=
  freeCount_eq_of_equiv (compEquiv hL) (passEquiv hL) (comp_passEquiv hL)

end Khovanov.SameLink

open Set Function Topology Filter

namespace Khovanov.PeriodicLift

variable {E : Type*} [TopologicalSpace E] [T2Space E]

/-- A curve in the image of an injective-mod-`1` periodic curve lifts continuously on `ℝ`. -/
theorem exists_lift_real {g : ℝ → E} (hg : Continuous g) (hp : Periodic g 1)
    (hinj : ∀ a b, g a = g b → ∃ k : ℤ, b = a + k) {f : ℝ → E} (hf : Continuous f)
    (hr : ∀ u, f u ∈ range g) : ∃ ψ : ℝ → ℝ, Continuous ψ ∧ ∀ u, g (ψ u) = f u := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let G : AddCircle (1 : ℝ) → E := hp.lift
  have hG : ∀ a : ℝ, G a = g a := fun a => rfl
  have hGc : Continuous G := by
    rw [(QuotientAddGroup.isQuotientMap_mk _).continuous_iff]
    exact hg
  have hGi : Injective G := by
    intro x y hxy
    induction x using QuotientAddGroup.induction_on
    induction y using QuotientAddGroup.induction_on
    rename_i a b
    obtain ⟨k, hk⟩ := hinj a b hxy
    rw [hk]
    simp
  have hrange : range G = range g := by
    ext y; constructor
    · rintro ⟨x, rfl⟩
      induction x using QuotientAddGroup.induction_on
      exact ⟨_, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
  set H := (hGc.isClosedEmbedding hGi).isEmbedding.toHomeomorph
  have hGH : ∀ y, G (H.symm y) = y := fun y => congrArg Subtype.val (H.apply_symm_apply y)
  have hmem : ∀ u, f u ∈ range G := fun u => hrange ▸ hr u
  let γ : C(ℝ, AddCircle (1 : ℝ)) := ⟨fun u => H.symm ⟨f u, hmem u⟩, by fun_prop⟩
  obtain ⟨t, ht⟩ := hr 0
  have hγ0 : ((t : ℝ) : AddCircle (1 : ℝ)) = γ 0 := by
    apply hGi
    simp only [γ, ContinuousMap.coe_mk, hGH, hG, ht]
  obtain ⟨Γ, ⟨-, hΓ⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts γ 0 t hγ0
  refine ⟨Γ, Γ.continuous, fun u => ?_⟩
  have e1 : ((Γ u : ℝ) : AddCircle (1 : ℝ)) = γ u := congrFun hΓ u
  rw [← hG, e1]
  simp only [γ, ContinuousMap.coe_mk, hGH]

end Khovanov.PeriodicLift

open Set Function Topology Filter

namespace Khovanov.PeriodicLift

variable {E : Type*}

/-- A continuous `ψ` with `ψ 1 = ψ 0 < ψ (1/2)` takes a value twice on `[0, 1)`. -/
lemma not_injOn_of_loop {ψ : ℝ → ℝ} (hψ : Continuous ψ) (h1 : ψ 1 = ψ 0)
    (h2 : ψ 0 < ψ (1 / 2)) : ¬ InjOn ψ (Ico 0 1) := by
  intro hi
  set c := (ψ 0 + ψ (1 / 2)) / 2 with hc
  obtain ⟨a, ha, hac⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hψ.continuousOn (show c ∈ Icc (ψ 0) (ψ (1 / 2)) from ⟨by linarith, by linarith⟩)
  obtain ⟨b, hb, hbc⟩ := intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 1)
    hψ.continuousOn (show c ∈ Icc (ψ 1) (ψ (1 / 2)) from ⟨by linarith, by linarith⟩)
  have hb1 : b ≠ 1 := by rintro rfl; rw [h1] at hbc; linarith
  have hab : a = b := hi ⟨ha.1, by linarith [ha.2]⟩ ⟨by linarith [hb.1], lt_of_le_of_ne hb.2 hb1⟩
    (hac.trans hbc.symm)
  have : a = 1 / 2 := le_antisymm ha.2 (hab ▸ hb.1)
  rw [this] at hac
  rw [hc] at hac; linarith

/-- A continuous `ψ` with `ψ 0 + 2 ≤ ψ 1` takes the value `ψ 0 + 1` inside `(0, 1)`. -/
lemma exists_mid_of_two {ψ : ℝ → ℝ} (hψ : Continuous ψ) (h : ψ 0 + 2 ≤ ψ 1) :
    ∃ w ∈ Ioo (0 : ℝ) 1, ψ w = ψ 0 + 1 := by
  obtain ⟨w, hw, hwc⟩ := intermediate_value_Icc zero_le_one hψ.continuousOn
    (show ψ 0 + 1 ∈ Icc (ψ 0) (ψ 1) from ⟨by linarith, by linarith⟩)
  refine ⟨w, ⟨lt_of_le_of_ne hw.1 ?_, lt_of_le_of_ne hw.2 ?_⟩, hwc⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

lemma int_eq_of_Ioo {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) (k : ℤ) (h : w = 0 + k) : False := by
  have h1 : (0 : ℝ) < k := by linarith [hw.1]
  have h2 : (k : ℝ) < 1 := by linarith [hw.2]
  have : (0 : ℤ) < k := by exact_mod_cast h1
  have : k < 1 := by exact_mod_cast h2
  omega

/-- Continuous integer-valued functions on `ℝ` are constant. -/
lemma const_of_int {d : ℝ → ℝ} (hd : Continuous d) (hk : ∀ u, ∃ k : ℤ, d u = k) (u : ℝ) :
    d u = d 0 := by
  by_contra hne
  obtain ⟨k, hk'⟩ := hk u
  obtain ⟨k0, hk0⟩ := hk 0
  rcases lt_or_gt_of_ne hne with h | h
  · have hm : (k : ℝ) + 1 / 2 ∈ Icc (d u) (d 0) := by
      rw [hk', hk0] at h ⊢
      have : k < k0 := by exact_mod_cast h
      have : (k : ℝ) + 1 ≤ k0 := by exact_mod_cast this
      constructor <;> linarith
    obtain ⟨w, hw⟩ := intermediate_value_univ u 0 hd hm
    obtain ⟨kw, hkw⟩ := hk w
    have : (2 : ℝ) * kw = 2 * k + 1 := by linarith
    have : 2 * kw = 2 * k + 1 := by exact_mod_cast this
    omega
  · have hm : (k0 : ℝ) + 1 / 2 ∈ Icc (d 0) (d u) := by
      rw [hk', hk0] at h ⊢
      have : k0 < k := by exact_mod_cast h
      have : (k0 : ℝ) + 1 ≤ k := by exact_mod_cast this
      constructor <;> linarith
    obtain ⟨w, hw⟩ := intermediate_value_univ 0 u hd hm
    obtain ⟨kw, hkw⟩ := hk w
    have : (2 : ℝ) * kw = 2 * k0 + 1 := by linarith
    have : 2 * kw = 2 * k0 + 1 := by exact_mod_cast this
    omega

variable {g f : ℝ → E} (hpg : Periodic g 1) (hig : ∀ a b, g a = g b → ∃ k : ℤ, b = a + k)
  (hpf : Periodic f 1) (hif : ∀ a b, f a = f b → ∃ k : ℤ, b = a + k)
  {ψ : ℝ → ℝ} (hψ : Continuous ψ) (he : ∀ u, g (ψ u) = f u)

include hig hpf he hψ in
lemma exists_shift : ∃ e : ℤ, ∀ u, ψ (u + 1) = ψ u + e := by
  have hk (u : ℝ) : ∃ k : ℤ, ψ (u + 1) - ψ u = k := by
    obtain ⟨k, hk⟩ := hig (ψ u) (ψ (u + 1)) (by rw [he, he, hpf])
    exact ⟨k, by linarith⟩
  obtain ⟨e, he0⟩ := hk 0
  refine ⟨e, fun u => ?_⟩
  have := const_of_int (d := fun u => ψ (u + 1) - ψ u) (by fun_prop) hk u
  linarith

lemma shift_int {e : ℤ} (hsh : ∀ u, ψ (u + 1) = ψ u + e) (u : ℝ) (k : ℤ) :
    ψ (u + k) = ψ u + k * e := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => push_cast at ih ⊢; rw [← add_assoc, hsh, ih]; ring
  | pred k ih =>
    have := hsh (u + (-(k : ℝ) - 1))
    push_cast at ih ⊢
    rw [show u + (-(k : ℝ) - 1) + 1 = u + -(k : ℝ) by ring, ih] at this
    linarith

include hif he in
lemma injOn_Ico : InjOn ψ (Ico 0 1) := by
  intro a ha b hb hab
  obtain ⟨k, hk⟩ := hif a b (by rw [← he, ← he, hab])
  by_contra hne
  have h1 : (k : ℝ) < 1 := by linarith [ha.1, hb.2]
  have h2 : (-1 : ℝ) < k := by linarith [ha.2, hb.1]
  have : k < 1 := by exact_mod_cast h1
  have : -1 < k := by exact_mod_cast h2
  have : k = 0 := by omega
  subst this
  simp at hk
  exact hne hk.symm

include hpg hig hpf hif hψ he in
/-- A continuous lift between two embedded circles is increasing of period shift `1` or
decreasing of period shift `-1`. -/
theorem mono_or_anti : (StrictMono ψ ∧ ∀ u, ψ (u + 1) = ψ u + 1) ∨
    (StrictAnti ψ ∧ ∀ u, ψ (u + 1) = ψ u - 1) := by
  obtain ⟨e, hsh⟩ := exists_shift hig hpf hψ he
  have hi := injOn_Ico hif he
  have hw (w : ℝ) (hw : w ∈ Ioo (0 : ℝ) 1) (h : ψ w = ψ 0 + 1 ∨ ψ w = ψ 0 - 1) : False := by
    have : f w = f 0 := by
      rw [← he, ← he]
      rcases h with h | h
      · rw [h, hpg]
      · rw [h, ← hpg (ψ 0 - 1)]; ring_nf
    obtain ⟨k, hk⟩ := hif 0 w this.symm
    exact int_eq_of_Ioo hw k hk
  have h1 : ψ 1 = ψ 0 + e := by simpa using hsh 0
  have he0 : e ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, add_zero] at h1
    have hne : ψ (1 / 2) ≠ ψ 0 := fun h =>
      absurd (hi ⟨by norm_num, by norm_num⟩ ⟨le_rfl, one_pos⟩ h) (by norm_num)
    rcases lt_or_gt_of_ne hne with h | h
    · exact not_injOn_of_loop (ψ := fun u => -ψ u) hψ.neg (by simp [h1]) (by simpa using h)
        (fun a ha b hb hab => hi ha hb (by simpa using hab))
    · exact not_injOn_of_loop hψ h1 h hi
  have he2 : e = 1 ∨ e = -1 := by
    by_contra hc
    rcases lt_or_gt_of_ne he0 with h | h
    · have : e ≤ -2 := by omega
      have : (e : ℝ) ≤ -2 := by exact_mod_cast this
      obtain ⟨w, hw', hwc⟩ := exists_mid_of_two (ψ := fun u => -ψ u) hψ.neg (by linarith)
      exact hw w hw' (Or.inr (by linarith))
    · have : 2 ≤ e := by omega
      have : (2 : ℝ) ≤ e := by exact_mod_cast this
      obtain ⟨w, hw', hwc⟩ := exists_mid_of_two hψ (by linarith)
      exact hw w hw' (Or.inl hwc)
  have hinj : Injective ψ := by
    intro a b hab
    obtain ⟨k, hk⟩ := hif a b (by rw [← he, ← he, hab])
    have := shift_int hsh a k
    rw [← hk, ← hab] at this
    have hke : (k : ℝ) * e = 0 := by linarith
    have : k * e = 0 := by exact_mod_cast hke
    rcases mul_eq_zero.1 this with h | h
    · rw [hk, h]; simp
    · exact absurd h he0
  rcases hψ.strictMono_of_inj hinj with hm | hm
  · left
    refine ⟨hm, fun u => ?_⟩
    have : ψ 0 < ψ 1 := hm one_pos
    rcases he2 with rfl | rfl
    · simpa using hsh u
    · push_cast at h1; linarith
  · right
    refine ⟨hm, fun u => ?_⟩
    have : ψ 1 < ψ 0 := hm one_pos
    rcases he2 with rfl | rfl
    · push_cast at h1; linarith
    · rw [hsh u]; push_cast; ring

end Khovanov.PeriodicLift

open Set Function Topology Filter

namespace Khovanov.PeriodicLift

lemma slope_eq_smul {γ γ' : ℝ → ℝ × ℝ} {ψ : ℝ → ℝ} (he : ∀ x, γ' (ψ x) = γ x)
    (hinj : Injective ψ) {u x : ℝ} (hx : x ≠ u) :
    slope γ u x = ((ψ x - ψ u) / (x - u)) • slope γ' (ψ u) (ψ x) := by
  have h1 : x - u ≠ 0 := sub_ne_zero.2 hx
  have h2 : ψ x - ψ u ≠ 0 := sub_ne_zero.2 (hinj.ne hx)
  simp only [slope_def_module, he, smul_smul]
  congr 1
  field_simp

lemma pos_quot_mono {ψ : ℝ → ℝ} (hm : StrictMono ψ) {u x : ℝ} (hx : x ≠ u) :
    0 < (ψ x - ψ u) / (x - u) := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact div_pos_of_neg_of_neg (by linarith [hm h]) (by linarith)
  · exact div_pos (by linarith [hm h]) (by linarith)

lemma neg_quot_anti {ψ : ℝ → ℝ} (hm : StrictAnti ψ) {u x : ℝ} (hx : x ≠ u) :
    (ψ x - ψ u) / (x - u) < 0 := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact div_neg_of_pos_of_neg (by linarith [hm h]) (by linarith)
  · exact div_neg_of_neg_of_pos (by linarith [hm h]) (by linarith)

/-- Under `γ = γ' ∘ ψ` with `ψ` continuous and injective, the velocities are parallel, with
nonnegative inner product if `ψ` increases and nonpositive if it decreases. -/
theorem velocity_parallel {γ γ' : ℝ → ℝ × ℝ} {ψ : ℝ → ℝ} {u : ℝ} {v w : ℝ × ℝ}
    (hγ : HasDerivAt γ v u) (hγ' : HasDerivAt γ' w (ψ u)) (hψ : Continuous ψ)
    (hinj : Injective ψ) (he : ∀ x, γ' (ψ x) = γ x) :
    v.1 * w.2 - v.2 * w.1 = 0 ∧ (StrictMono ψ → 0 ≤ v.1 * w.1 + v.2 * w.2) ∧
      (StrictAnti ψ → v.1 * w.1 + v.2 * w.2 ≤ 0) := by
  have t1 : Tendsto (slope γ u) (𝓝[≠] u) (𝓝 v) := hasDerivAt_iff_tendsto_slope.1 hγ
  have tψ : Tendsto ψ (𝓝[≠] u) (𝓝[≠] (ψ u)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hψ.tendsto u).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun x hx => hinj.ne hx)
  have t2 : Tendsto (fun x => slope γ' (ψ u) (ψ x)) (𝓝[≠] u) (𝓝 w) :=
    (hasDerivAt_iff_tendsto_slope.1 hγ').comp tψ
  have td := ((((continuous_fst.tendsto v).comp t1).mul ((continuous_snd.tendsto w).comp t2)).sub
    (((continuous_snd.tendsto v).comp t1).mul ((continuous_fst.tendsto w).comp t2)))
  have tp := ((((continuous_fst.tendsto v).comp t1).mul ((continuous_fst.tendsto w).comp t2)).add
    (((continuous_snd.tendsto v).comp t1).mul ((continuous_snd.tendsto w).comp t2)))
  have hQ : ∀ᶠ x in 𝓝[≠] u, slope γ u x =
      ((ψ x - ψ u) / (x - u)) • slope γ' (ψ u) (ψ x) :=
    eventually_nhdsWithin_of_forall fun x hx => slope_eq_smul he hinj hx
  refine ⟨?_, fun hm => ?_, fun hm => ?_⟩
  · refine tendsto_nhds_unique td (tendsto_const_nhds.congr' ?_)
    filter_upwards [hQ] with x hx
    simp only [Function.comp, hx, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · refine ge_of_tendsto tp ?_
    filter_upwards [hQ, self_mem_nhdsWithin] with x hx hxu
    simp only [Function.comp, hx, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have := pos_quot_mono hm hxu
    nlinarith [sq_nonneg (slope γ' (ψ u) (ψ x)).1, sq_nonneg (slope γ' (ψ u) (ψ x)).2]
  · refine le_of_tendsto tp ?_
    filter_upwards [hQ, self_mem_nhdsWithin] with x hx hxu
    simp only [Function.comp, hx, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have := neg_quot_anti hm hxu
    nlinarith [sq_nonneg (slope γ' (ψ u) (ψ x)).1, sq_nonneg (slope γ' (ψ u) (ψ x)).2]

end Khovanov.PeriodicLift

open Set Function Topology Filter

namespace Khovanov.SameLink

open PlaneDiagram

variable {D D' : PlaneDiagram}

lemma fract_of_pt {r : Pass D} {v : ℝ} (h : D.toFun r.comp v = r.pt) : Int.fract v = r.t := by
  obtain ⟨-, k, hk⟩ := D.eq _ _ _ _ h
  rw [show v = r.t - k by unfold Pass.t at hk ⊢; linarith, Int.fract_sub_intCast, fract_t]

lemma toFun_of_fract {r : Pass D} {v : ℝ} (h : Int.fract v = r.t) : D.toFun r.comp v = r.pt := by
  rw [← Pass.toFun_fract, h]; rfl

variable (hL : (⋃ i, range (D.toFun i)) = ⋃ i, range (D'.toFun i))

lemma exists_reparam (i : Fin D.n) : ∃ ψ : ℝ → ℝ, Continuous ψ ∧
    (∀ u, D'.toFun (compEquiv hL i) (ψ u) = D.toFun i u) ∧
    ((StrictMono ψ ∧ ∀ u, ψ (u + 1) = ψ u + 1) ∨ (StrictAnti ψ ∧ ∀ u, ψ (u + 1) = ψ u - 1)) := by
  obtain ⟨ψ, hc, he⟩ := PeriodicLift.exists_lift_real (D'.smooth (compEquiv hL i)).continuous
    (D'.periodic _) (fun a b h => (D'.eq _ _ a b h).2) (D.smooth i).continuous
    (fun u => (range_compMap hL i) ▸ ⟨u, rfl⟩)
  exact ⟨ψ, hc, he, PeriodicLift.mono_or_anti (D'.periodic _) (fun a b h => (D'.eq _ _ a b h).2)
    (D.periodic i) (fun a b h => (D.eq _ _ a b h).2) hc he⟩

variable (ψ : Fin D.n → ℝ → ℝ) (hψc : ∀ i, Continuous (ψ i))
  (hψe : ∀ i u, D'.toFun (compEquiv hL i) (ψ i u) = D.toFun i u)

include hψe in
lemma pt_lift {p : Pass D} {s : ℝ} (hs : Int.fract s = p.t) :
    D'.toFun (passEquiv hL p).comp (ψ p.comp s) = (passEquiv hL p).pt := by
  rw [comp_passEquiv, hψe, pt_passEquiv, toFun_of_fract hs]

include hψe in
lemma fract_lift {p : Pass D} {s : ℝ} (hs : Int.fract s = p.t) :
    Int.fract (ψ p.comp s) = (passEquiv hL p).t :=
  fract_of_pt (pt_lift hL ψ hψe hs)

include hψe in
/-- No pass of `D'` sits at the image of a parameter strictly between two with no pass of `D`
between them. -/
lemma no_pass_between {i : Fin D.n} {s u : ℝ}
    (hbet : ∀ r : Pass D, r.comp = i → ∀ v : ℝ, Int.fract v = r.t → ¬ (s < v ∧ v < u))
    {r' : Pass D'} (hr' : r'.comp = compEquiv hL i) {v : ℝ} (hv : Int.fract v = r'.t)
    {w : ℝ} (hw : s < w ∧ w < u) (hwv : ψ i w = v) : False := by
  set r := (passEquiv hL).symm r'
  have hrr : passEquiv hL r = r' := Equiv.apply_symm_apply _ r'
  have hrc : r.comp = i := by
    apply (compEquiv hL).injective
    rw [← comp_passEquiv, hrr, hr']
  refine hbet r hrc w (fract_of_pt ?_) hw
  rw [hrc, ← hψe, hwv, ← hr', toFun_of_fract hv, ← hrr, pt_passEquiv]

include hψc hψe in
lemma passEquiv_succ_mono {p : Pass D} (hm : StrictMono (ψ p.comp))
    (hper : ∀ u, ψ p.comp (u + 1) = ψ p.comp u + 1) :
    passEquiv hL (succ D p) = succ D' (passEquiv hL p) := by
  obtain ⟨hc, s, u, hs, hu, h1, h2, hbet⟩ := eq_succ_iff.1 (rfl : succ D p = succ D p)
  set q := succ D p
  refine eq_succ_iff.2 ⟨by rw [comp_passEquiv, comp_passEquiv, hc], ψ p.comp s, ψ p.comp u,
    fract_lift hL ψ hψe hs, by rw [← hc]; exact fract_lift hL ψ hψe hu, hm h1, ?_, ?_⟩
  · rw [← hper]; exact hm.monotone h2
  · intro r' hr' v hv ⟨hv1, hv2⟩
    obtain ⟨w, hw, hwv⟩ := intermediate_value_Icc h1.le (hψc p.comp).continuousOn
      (show v ∈ Icc (ψ p.comp s) (ψ p.comp u) from ⟨hv1.le, hv2.le⟩)
    refine no_pass_between hL ψ hψe hbet (by rw [hr', comp_passEquiv]) hv
      ⟨lt_of_le_of_ne hw.1 ?_, lt_of_le_of_ne hw.2 ?_⟩ hwv
    · rintro rfl; exact absurd hwv (ne_of_lt hv1)
    · rintro rfl; exact absurd hwv (ne_of_gt hv2)

include hψc hψe in
lemma passEquiv_succ_anti {p : Pass D} (hm : StrictAnti (ψ p.comp))
    (hper : ∀ u, ψ p.comp (u + 1) = ψ p.comp u - 1) :
    passEquiv hL p = succ D' (passEquiv hL (succ D p)) := by
  obtain ⟨hc, s, u, hs, hu, h1, h2, hbet⟩ := eq_succ_iff.1 (rfl : succ D p = succ D p)
  set q := succ D p
  have hq : Int.fract (ψ p.comp u) = (passEquiv hL q).t := by
    rw [← hc]; exact fract_lift hL ψ hψe hu
  refine eq_succ_iff.2 ⟨by rw [comp_passEquiv, comp_passEquiv, hc], ψ p.comp u, ψ p.comp s,
    hq, fract_lift hL ψ hψe hs, hm h1, ?_, ?_⟩
  · have := hm.antitone h2
    rw [hper] at this; linarith
  · intro r' hr' v hv ⟨hv1, hv2⟩
    obtain ⟨w, hw, hwv⟩ := intermediate_value_Icc' h1.le (hψc p.comp).continuousOn
      (show v ∈ Icc (ψ p.comp u) (ψ p.comp s) from ⟨hv1.le, hv2.le⟩)
    refine no_pass_between hL ψ hψe hbet (by rw [hr', comp_passEquiv, hc]) hv
      ⟨lt_of_le_of_ne hw.1 ?_, lt_of_le_of_ne hw.2 ?_⟩ hwv
    · rintro rfl; exact absurd hwv (ne_of_gt hv2)
    · rintro rfl; exact absurd hwv (ne_of_lt hv1)

end Khovanov.SameLink

open Set Function Topology Filter

namespace Khovanov.SameLink

open PlaneDiagram

variable {D D' : PlaneDiagram} (hL : (⋃ i, range (D.toFun i)) = ⋃ i, range (D'.toFun i))
  (ψ : Fin D.n → ℝ → ℝ) (hψc : ∀ i, Continuous (ψ i))
  (hψe : ∀ i u, D'.toFun (compEquiv hL i) (ψ i u) = D.toFun i u) (rv : Fin D.n → Bool)
  (hfw : ∀ i, rv i = false → StrictMono (ψ i) ∧ ∀ u, ψ i (u + 1) = ψ i u + 1)
  (hbw : ∀ i, rv i = true → StrictAnti (ψ i) ∧ ∀ u, ψ i (u + 1) = ψ i u - 1)

/-- The sign of the reparametrisation of a component. -/
def revSign (b : Bool) : SignType := if b then -1 else 1

include hψc hψe hfw hbw in
/-- The velocity of `D` is a multiple of that of `D'`, positive or negative with `ψ`. -/
lemma velocity_smul (i : Fin D.n) (s : ℝ) : ∃ c : ℝ, SignType.sign c = revSign (rv i) ∧
    D.velocity i s = c • D'.velocity (compEquiv hL i) (ψ i s) := by
  set v := D.velocity i s
  set w := D'.velocity (compEquiv hL i) (ψ i s)
  have hinj : Injective (ψ i) := by
    cases h : rv i
    · exact (hfw i h).1.injective
    · exact (hbw i h).1.injective
  obtain ⟨hdet, hmo, han⟩ := PeriodicLift.velocity_parallel (hasDerivAt_proj i s)
    (hasDerivAt_proj (compEquiv hL i) (ψ i s)) (hψc i) hinj
    (fun x => by simp only [hψe])
  have hw : w ≠ 0 := D'.deriv_ne_zero _ _
  have hv : v ≠ 0 := D.deriv_ne_zero _ _
  have hN : 0 < w.1 ^ 2 + w.2 ^ 2 := by
    rcases (show w.1 ≠ 0 ∨ w.2 ≠ 0 by
      by_contra hc; push Not at hc; exact hw (Prod.ext hc.1 hc.2)) with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg w.2]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg w.1]
  set c := (v.1 * w.1 + v.2 * w.2) / (w.1 ^ 2 + w.2 ^ 2)
  have hvc : v = c • w := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, smul_eq_mul, c]
      field_simp
      linear_combination w.2 * hdet
    · simp only [Prod.smul_snd, smul_eq_mul, c]
      field_simp
      linear_combination (-w.1) * hdet
  have hc0 : v.1 * w.1 + v.2 * w.2 ≠ 0 := by
    intro h
    apply hv
    rw [hvc, show c = 0 by simp [c, h], zero_smul]
  refine ⟨c, ?_, hvc⟩
  unfold revSign
  cases h : rv i
  · exact sign_pos (div_pos (lt_of_le_of_ne (hmo (hfw i h).1) (Ne.symm hc0)) hN)
  · exact sign_neg (div_neg_of_neg_of_pos (lt_of_le_of_ne (han (hbw i h).1) hc0) hN)

include hψc hψe hfw hbw in
lemma crossingSign_rel (a b : Pass D) :
    D.crossingSign a.comp a.t b.comp b.t = revSign (rv a.comp) * revSign (rv b.comp) *
      D'.crossingSign (passEquiv hL a).comp (passEquiv hL a).t (passEquiv hL b).comp
        (passEquiv hL b).t := by
  obtain ⟨ca, hca, hva⟩ := velocity_smul hL ψ hψc hψe rv hfw hbw a.comp a.t
  obtain ⟨cb, hcb, hvb⟩ := velocity_smul hL ψ hψc hψe rv hfw hbw b.comp b.t
  rw [← fract_lift hL ψ hψe (fract_t a), ← fract_lift hL ψ hψe (fract_t b),
    comp_passEquiv, comp_passEquiv, crossingSign_fract, ← hca, ← hcb]
  unfold crossingSign
  rw [hva, hvb, ← sign_mul, ← sign_mul]
  congr 1
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma revSign_mul_self (b : Bool) : revSign b * revSign b = 1 := by
  cases b <;> simp [revSign]

include hψc hψe hfw hbw in
lemma passEquiv_ε (p : Pass D) : ε (passEquiv hL p).cross =
    if rv p.comp = rv (partner D p).comp then ε p.cross else -ε p.cross := by
  set f := passEquiv hL
  have hov := passEquiv_over hL
  set o := overPass p.cross
  have hc : (f p).cross = (f o).cross := by
    cases h : p.over
    · rw [eq_underPass h, underPass, passEquiv_partner, cross_partner]
    · exact congrArg (fun q => (f q).cross) (eq_overPass h)
  have h1 : overPass (f o).cross = f o := transfer_overPass f hov p.cross
  have h2 : underPass (f o).cross = f (partner D o) := by
    rw [underPass, h1, passEquiv_partner]
  have hrel := crossingSign_rel hL ψ hψc hψe rv hfw hbw o (partner D o)
  have hs : sgn (f o).cross = revSign (rv o.comp) * revSign (rv (partner D o).comp) *
      sgn p.cross := by
    rw [sgn, h1, h2]
    change _ = _ * D.crossingSign o.comp o.t (underPass p.cross).comp (underPass p.cross).t
    rw [underPass, hrel, ← mul_assoc, mul_mul_mul_comm, revSign_mul_self,
      revSign_mul_self, one_mul, one_mul]
  have hsym : (rv p.comp = rv (partner D p).comp) ↔
      (rv o.comp = rv (partner D o).comp) := by
    cases h : p.over
    · have hp : p = partner D o := eq_underPass h
      rw [hp, partner_partner]; exact eq_comm
    · have hp : p = o := eq_overPass h
      rw [hp]
  apply Units.val_injective
  rw [hc, ε_coe, hs]
  have h0 := sgn_ne_zero p.cross
  by_cases hr : rv p.comp = rv (partner D p).comp
  · have hr' := hsym.1 hr
    rw [if_pos hr, ε_coe, hr']
    cases rv (partner D o).comp <;> simp [revSign]
  · have hr' : ¬ rv o.comp = rv (partner D o).comp := fun h => hr (hsym.2 h)
    rw [if_neg hr, Units.val_neg, ε_coe]
    revert hr'
    cases rv o.comp <;> cases rv (partner D o).comp <;> simp [revSign]

omit hL in
/-- Diagrams of the same link have isomorphic codes. -/
theorem code_same_set (hL : (⋃ i, range (D.toFun i)) = ⋃ i, range (D'.toFun i)) :
    Nonempty (Code.LinkCode.Iso (code D) (code D')) := by
  classical
  choose ψ hψc hψe hψm using exists_reparam hL
  let rv : Fin D.n → Bool := fun i => decide (StrictAnti (ψ i))
  have hfw (i : Fin D.n) (h : rv i = false) :
      StrictMono (ψ i) ∧ ∀ u, ψ i (u + 1) = ψ i u + 1 := by
    refine (hψm i).resolve_right fun ⟨ha, _⟩ => ?_
    simp [rv, ha] at h
  have hbw (i : Fin D.n) (h : rv i = true) :
      StrictAnti (ψ i) ∧ ∀ u, ψ i (u + 1) = ψ i u - 1 := by
    refine (hψm i).resolve_left fun ⟨hm, _⟩ => ?_
    have ha : StrictAnti (ψ i) := by simpa [rv] using h
    exact absurd (hm (zero_lt_one' ℝ)) (ha (zero_lt_one' ℝ)).not_gt
  exact PlaneDiagram.nonempty_iso_of_pass_equiv (passEquiv hL) (fun p => rv p.comp)
    (fun p => by simp only [succ_comp]) (passEquiv_over hL) (passEquiv_partner hL)
    (passEquiv_ε hL ψ hψc hψe rv hfw hbw)
    (fun p h => passEquiv_succ_mono hL ψ hψc hψe (hfw _ h).1 (hfw _ h).2)
    (fun p h => passEquiv_succ_anti hL ψ hψc hψe (hbw _ h).1 (hbw _ h).2) (freeCount_eq hL)

omit hL in
/-- Diagrams of the same link have isomorphic codes, keeping the points of the crossings. -/
theorem code_same_set_pt (hL : (⋃ i, range (D.toFun i)) = ⋃ i, range (D'.toFun i)) :
    ∃ φ : Code.LinkCode.Iso (code D) (code D'), ∀ c, (φ.e c).1 = c.1 := by
  classical
  choose ψ hψc hψe hψm using exists_reparam hL
  let rv : Fin D.n → Bool := fun i => decide (StrictAnti (ψ i))
  have hfw (i : Fin D.n) (h : rv i = false) :
      StrictMono (ψ i) ∧ ∀ u, ψ i (u + 1) = ψ i u + 1 := by
    refine (hψm i).resolve_right fun ⟨ha, _⟩ => ?_
    simp [rv, ha] at h
  have hbw (i : Fin D.n) (h : rv i = true) :
      StrictAnti (ψ i) ∧ ∀ u, ψ i (u + 1) = ψ i u - 1 := by
    refine (hψm i).resolve_left fun ⟨hm, _⟩ => ?_
    have ha : StrictAnti (ψ i) := by simpa [rv] using h
    exact absurd (hm (zero_lt_one' ℝ)) (ha (zero_lt_one' ℝ)).not_gt
  obtain ⟨φ, hφ⟩ := PlaneDiagram.exists_iso_of_pass_equiv (passEquiv hL) (fun p => rv p.comp)
    (fun p => by simp only [succ_comp]) (passEquiv_over hL) (passEquiv_partner hL)
    (passEquiv_ε hL ψ hψc hψe rv hfw hbw)
    (fun p h => passEquiv_succ_mono hL ψ hψc hψe (hfw _ h).1 (hfw _ h).2)
    (fun p h => passEquiv_succ_anti hL ψ hψc hψe (hbw _ h).1 (hbw _ h).2) (freeCount_eq hL)
  refine ⟨φ, fun c => ?_⟩
  rw [hφ]
  change (passEquiv hL (overPass c)).pt.1 = c.1
  rw [pt_passEquiv]
  exact PlaneDiagram.a5s.pt_fst_overPass (D := D) c

end Khovanov.SameLink
