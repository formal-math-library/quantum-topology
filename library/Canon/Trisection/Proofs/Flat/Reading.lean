/-
Reading data in handle form from curves seen from above.
-/
import Canon.Trisection.Proofs.Flat.Meetings

/-!
# Reading curves seen from above

Disjoint curves seen from above, transverse to the meridians and the rims, make a link plumbed in
the charts at the handles.  Data in handle form are read from it by sorting the points on every
arc along its axis and those of every curve by their parameters.

## Main results

* `HandleCalculus.Flat.exists_isPlumbedReading`: the data exist.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Flat

open Canon Canon.SurgeryDiagram
open Canon.RegularFunction (incl)

/-- A finite set is listed by increasing values of a function that tells its members apart. -/
theorem exists_sorted {α : Type*} {A : Set α} (hA : A.Finite) {f : α → ℝ} (hf : InjOn f A) :
    ∃ (m : ℕ) (e : Fin m → α), StrictMono (f ∘ e) ∧ ∀ a, (∃ l, e l = a) ↔ a ∈ A := by
  classical
  set o := (hA.toFinset.image f).orderIsoOfFin rfl
  have h : ∀ l, ∃ a ∈ A, f a = o l := fun l => by
    obtain ⟨a, ha, e⟩ := Finset.mem_image.1 (o l).2
    exact ⟨a, hA.mem_toFinset.1 ha, e⟩
  choose e he hfe using h
  refine ⟨_, e, fun a b hab => ?_, fun a => ⟨?_, fun ha => ?_⟩⟩
  · simp only [comp_apply, hfe]
    exact o.strictMono hab
  · rintro ⟨l, rfl⟩
    exact he l
  · refine ⟨o.symm ⟨f a, Finset.mem_image_of_mem f (hA.mem_toFinset.2 ha)⟩, hf (he _) ha ?_⟩
    rw [hfe, OrderIso.apply_symm_apply]

/-- The sign recording a condition. -/
def signOf (P : Prop) : ℤˣ :=
  open scoped Classical in if P then 1 else -1

theorem signOf_eq_one (P : Prop) : signOf P = 1 ↔ P := by
  unfold signOf
  split_ifs with h <;> simp [h]

variable {n : ℕ} {w : BraidWord (n + 1)} {N : ℕ} {σ : Fin N → Fin (codeWord w).length}
  {hσ : Injective σ}

/-- A point over a unit square is over no other one. -/
theorem eq_of_mem_over {i i' : Fin N} {x : EuclideanSpace ℝ (Fin 3)}
    (h : x ∈ (charts w σ hσ).over i 1) (h' : x ∈ (charts w σ hσ).over i' 1) : i = i' := by
  by_contra hne
  have key : ∀ k, (charts w σ hσ).map k '' closedSquare 1 ⊆
      (charts w σ hσ).map k '' closedSquare 2 := fun k =>
    image_mono (prod_mono (Icc_subset_Icc (by norm_num) (by norm_num))
      (Icc_subset_Icc (by norm_num) (by norm_num)))
  exact disjoint_left.1 ((charts w σ hσ).disjoint hne) (key _ h) (key _ h')

/-- A point on the first arc at one handle is on none of the second ones. -/
theorem notMem_betaArc_of_mem_alphaArc {i i' : Fin N} {x : EuclideanSpace ℝ (Fin 3)}
    (h : x ∈ (charts w σ hσ).alphaArc i) : x ∉ (charts w σ hσ).betaArc i' := fun h' => by
  obtain rfl := eq_of_mem_over h.1 h'.1
  exact lt_asymm h.2.2 h'.2.2

/-- Of what is seen, a point on the first arc is known by its first coordinate. -/
theorem eq_of_coord_fst_eq {i : Fin N} {x y : EuclideanSpace ℝ (Fin 3)} (hx : IsVisible w x)
    (hy : IsVisible w y) (hxm : x ∈ (charts w σ hσ).alphaArc i)
    (hym : y ∈ (charts w σ hσ).alphaArc i)
    (e : ((charts w σ hσ).coord i x).1 = ((charts w σ hσ).coord i y).1) : x = y := by
  have key : ∀ {p}, IsVisible w p → p ∈ (charts w σ hσ).alphaArc i →
      p = handlePoint w (σ i) (0, -((charts w σ hσ).coord i p).1 / 4, 0) := by
    rintro p hp ⟨hov, hc, hlt⟩
    obtain ⟨h1, -, he⟩ := exists_of_mem_over (by norm_num) hov
    rw [hc, mul_zero] at he
    rw [abs_le] at h1
    have hu : |-((charts w σ hσ).coord i p).1 / 4| ≤ 1 / 2 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have hsh := hp.isShown he (by simp only [abs_zero, zero_add]; linarith)
    have h0 : p 2 / handleScale = 0 := (hsh.eq_zero_or_high hu).resolve_right fun h => by
      have h' := h.1
      simp only [lt_div_iff₀ handleScale_pos] at h'
      change p 2 < handleScale / 2 at hlt
      linarith [handleScale_pos]
    rwa [h0] at he
  rw [key hx hxm, key hy hym, e]

/-- Of what is seen, a point on the second arc is known by its second coordinate. -/
theorem eq_of_coord_snd_eq {i : Fin N} {x y : EuclideanSpace ℝ (Fin 3)} (hx : IsVisible w x)
    (hy : IsVisible w y) (hxm : x ∈ (charts w σ hσ).betaArc i)
    (hym : y ∈ (charts w σ hσ).betaArc i)
    (e : ((charts w σ hσ).coord i x).2 = ((charts w σ hσ).coord i y).2) : x = y := by
  have key : ∀ {p}, IsVisible w p → p ∈ (charts w σ hσ).betaArc i →
      ∃ h, 1 < h ∧ potential (5 / 8 * ((charts w σ hσ).coord i p).2) h = 0 ∧
        p = handlePoint w (σ i) (5 / 8 * ((charts w σ hσ).coord i p).2, 0, h) := by
    rintro p hp ⟨hov, hc, hlt⟩
    obtain ⟨-, h2, he⟩ := exists_of_mem_over (by norm_num) hov
    rw [hc, neg_zero, zero_div] at he
    change handleScale / 2 < p 2 at hlt
    have hh : 1 / 2 < p 2 / handleScale := by rw [lt_div_iff₀ handleScale_pos]; linarith
    have hsh := hp.isShown he (by
      simp only [abs_mul, abs_zero, add_zero]
      norm_num
      linarith)
    obtain ⟨-, hy⟩ := hsh.arch_of_ne_zero (show p 2 / handleScale ≠ 0 by linarith)
    have e := bump_eq_iff.1 hsh.1
    simp only [zero_pow two_ne_zero, add_zero] at e hy
    exact ⟨_, hy, e.symm, he⟩
  obtain ⟨a, ha, ha0, hxa⟩ := key hx hxm
  obtain ⟨b, hb, hb0, hyb⟩ := key hy hym
  rw [← e] at hb0 hyb
  rw [hxa, hyb, eq_of_potential_eq ha hb ha0.ge (ha0.trans hb0.symm)]

variable {p q g : ℕ} {σ : Fin (p + q) → Fin (codeWord w).length}
  (γ : Fin g → SimpleClosedCurve (𝓡 2) (surfaceFunction w).ZeroSet)
  (hγ : Pairwise fun i j => Disjoint (γ i).range (γ j).range)

/-- Curves seen from above and transverse to the meridians and the rims are read. -/
theorem exists_isPlumbedReading (o : ManifoldOrientation (𝓡 2) (surfaceFunction w).ZeroSet)
    (hσ : Bijective σ) (hvis : ∀ j, (γ j).range ⊆ visibleSet w)
    (hA : ∀ i j, ((handledSphere w).meridian (σ i)).IsTransverse (γ j))
    (hB : ∀ i j, ((handledSphere w).rim (σ i)).IsTransverse (γ j)) :
    ∃ (F : HandleForm p q g) (place : F.Meet → Fin g × ℝ),
      IsPlumbedReading (charts w σ hσ.1) (curvesLink γ hγ) F place := by
  classical
  set P := charts w σ hσ.1
  have hv : ∀ j t, IsVisible w (incl (γ j t)) := fun j t => hvis j ⟨t, rfl⟩
  set A : Fin (p + q) → Set (Fin g × ℝ) := fun i =>
    {x | x.2 ∈ Ico (0 : ℝ) 1 ∧ incl (γ x.1 x.2) ∈ P.alphaArc i}
  set B : Fin (p + q) → Set (Fin g × ℝ) := fun i =>
    {x | x.2 ∈ Ico (0 : ℝ) 1 ∧ incl (γ x.1 x.2) ∈ P.betaArc i}
  have hfin : ∀ (T : Set (Fin g × ℝ)) (c : SimpleClosedCurve (𝓡 2) (surfaceFunction w).ZeroSet),
      (∀ j, c.IsTransverse (γ j)) →
      (∀ x ∈ T, x.2 ∈ Ico (0 : ℝ) 1 ∧ γ x.1 x.2 ∈ c.range) → T.Finite := fun T c hc hT =>
    (finite_iUnion fun j => (finite_setOf_mem_range o (hc j)).image (Prod.mk j)).subset
      fun x hx => mem_iUnion.2 ⟨x.1, x.2, hT x hx, rfl⟩
  have hAfin : ∀ i, (A i).Finite := fun i => hfin _ _ (hA i) fun x hx =>
    ⟨hx.1, (mem_alphaArc_iff (hv x.1 x.2)).1 hx.2⟩
  have hBfin : ∀ i, (B i).Finite := fun i => hfin _ _ (hB i) fun x hx =>
    ⟨hx.1, (mem_betaArc_iff (hv x.1 x.2)).1 hx.2⟩
  -- a place is known by its point
  have heq : ∀ x y : Fin g × ℝ, x.2 ∈ Ico (0 : ℝ) 1 → y.2 ∈ Ico (0 : ℝ) 1 →
      incl (γ x.1 x.2) = incl (γ y.1 y.2) → x = y := fun x y hx hy e => by
    obtain ⟨hj, z, hz⟩ := (curvesLink γ hγ).eq_imp x.1 y.1 x.2 y.2 e
    have h1 : z < 1 := by exact_mod_cast (show (z : ℝ) < 1 by linarith [hx.1, hy.2])
    have h2 : -1 < z := by exact_mod_cast (show (-1 : ℝ) < z by linarith [hx.2, hy.1])
    obtain rfl : z = 0 := by omega
    exact Prod.ext hj (by simpa using hz.symm)
  choose nA eA heA hAmem using fun i => exists_sorted (hAfin i)
    (f := fun x => -(P.coord i (incl (γ x.1 x.2))).1) fun x hx y hy e => heq x y hx.1 hy.1
      (eq_of_coord_fst_eq (hv _ _) (hv _ _) hx.2 hy.2 (neg_inj.1 e))
  choose nB eB heB hBmem using fun i : Fin p => exists_sorted (hBfin (dualHandle i))
    (f := fun x => (P.coord (dualHandle i) (incl (γ x.1 x.2))).2) fun x hx y hy e =>
      heq x y hx.1 hy.1 (eq_of_coord_snd_eq (hv _ _) (hv _ _) hx.2 hy.2 e)
  let place : ((Σ i : Fin p, Fin (nA (dualHandle i))) ⊕ (Σ i : Fin p, Fin (nB i))) ⊕
      (Σ i : Fin q, Fin (nA (dottedHandle i))) → Fin g × ℝ :=
    Sum.elim (Sum.elim (fun a => eA _ a.2) fun b => eB _ b.2) fun c => eA _ c.2
  have hAe : ∀ i l, eA i l ∈ A i := fun i l => (hAmem i _).1 ⟨l, rfl⟩
  have hBe : ∀ i l, eB i l ∈ B (dualHandle i) := fun i l => (hBmem i _).1 ⟨l, rfl⟩
  have hinj : Injective place := by
    have hAA : ∀ i i' l l', eA i l = eA i' l' → i = i' := fun i i' l l' e =>
      eq_of_mem_over (hAe i l).2.1 (e ▸ (hAe i' l').2.1)
    have hAB : ∀ i i' l l', eA i l ≠ eB i' l' := fun i i' l l' e =>
      notMem_betaArc_of_mem_alphaArc (hAe i l).2 (e ▸ (hBe i' l').2)
    rintro ((⟨i, l⟩ | ⟨i, l⟩) | ⟨i, l⟩) ((⟨i', l'⟩ | ⟨i', l'⟩) | ⟨i', l'⟩) e <;>
      simp only [place, Sum.elim_inl, Sum.elim_inr] at e
    · obtain rfl := Fin.castAdd_injective _ _ (hAA _ _ _ _ e)
      rw [(heA _).injective.of_comp e]
    · exact absurd e (hAB _ _ _ _)
    · exact absurd (congrArg Fin.val (hAA _ _ _ _ e)) (by simp; omega)
    · exact absurd e.symm (hAB _ _ _ _)
    · obtain rfl := Fin.castAdd_injective _ _
        (eq_of_mem_over (hBe i l).2.1 (e ▸ (hBe i' l').2.1))
      rw [(heB _).injective.of_comp e]
    · exact absurd e.symm (hAB _ _ _ _)
    · exact absurd (congrArg Fin.val (hAA _ _ _ _ e)) (by simp; omega)
    · exact absurd e (hAB _ _ _ _)
    · obtain rfl := Fin.natAdd_injective _ _ (hAA _ _ _ _ e)
      rw [(heA _).injective.of_comp e]
  have hmem : ∀ x, (place x).2 ∈ Ico (0 : ℝ) 1 := by
    rintro ((a | b) | c)
    exacts [(hAe _ _).1, (hBe _ _).1, (hAe _ _).1]
  choose nM eM heM hMmem using fun j : Fin g => exists_sorted
    (Set.toFinite {x | (place x).1 = j}) (f := fun x => (place x).2) fun x hx y hy e =>
      hinj (Prod.ext (Eq.trans hx (Eq.symm hy)) e)
  refine ⟨⟨fun i => nA (dualHandle i), nB, fun i => nA (dottedHandle i),
    fun a => signOf (0 < (deriv (fun t => P.coord (dualHandle a.1)
      (incl (γ (place (.inl (.inl a))).1 t))) (place (.inl (.inl a))).2).2),
    fun b => signOf ((deriv (fun t => P.coord (dualHandle b.1)
      (incl (γ (place (.inl (.inr b))).1 t))) (place (.inl (.inr b))).2).1 < 0),
    fun c => signOf (0 < (deriv (fun t => P.coord (dottedHandle c.1)
      (incl (γ (place (.inr c)).1 t))) (place (.inr c)).2).2),
    fun _ => true, fun j => List.ofFn (eM j)⟩, place, ?_⟩
  constructor
  · exact isPlumbed_of_isVisible hσ _ hv
  · exact hmem
  · exact hinj
  · intro j t ht
    constructor
    · rintro ⟨((a | b) | c), e⟩
      · have h := (hAe (dualHandle a.1) a.2).2
        rw [show eA _ a.2 = _ from e] at h
        exact .inl ⟨_, h⟩
      · have h := (hBe b.1 b.2).2
        rw [show eB _ b.2 = _ from e] at h
        exact .inr ⟨_, h⟩
      · have h := (hAe (dottedHandle c.1) c.2).2
        rw [show eA _ c.2 = _ from e] at h
        exact .inl ⟨_, h⟩
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · obtain ⟨l, hl⟩ := (hAmem i (j, t)).2 ⟨ht, hi⟩
        induction i using Fin.addCases with
        | left i => exact ⟨.inl (.inl ⟨i, l⟩), hl⟩
        | right i => exact ⟨.inr ⟨i, l⟩, hl⟩
      · obtain ⟨l, hl⟩ := (hBmem i (j, t)).2 ⟨ht, hi⟩
        exact ⟨.inl (.inr ⟨i, l⟩), hl⟩
  · exact fun a => (hAe _ _).2
  · exact fun b => (hBe _ _).2
  · exact fun c => (hAe _ _).2
  · exact fun i a b hab => neg_lt_neg_iff.1 (heA (dualHandle i) hab)
  · exact fun i a b hab => heB i hab
  · exact fun i a b hab => neg_lt_neg_iff.1 (heA (dottedHandle i) hab)
  · exact fun a => signOf_eq_one _
  · exact fun b => signOf_eq_one _
  · exact fun c => signOf_eq_one _
  · exact fun _ => rfl
  · exact fun j t i hi => deriv_coord_snd_ne_zero (hA i j) (hv j t) hi
  · exact fun j t i hi => deriv_coord_fst_ne_zero (hB i j) (hv j t) hi
  · exact fun j => List.pairwise_ofFn.2 fun a b hab => heM j hab
  · exact fun j x => List.mem_ofFn.trans (hMmem j x)

end HandleCalculus.Flat

end
