import Canon.Topology.Knot.Polynomial.Existence.SkeinLocal
import Canon.Topology.Knot.Polynomial.Existence.SkeinMatch
import Canon.Topology.Knot.Polynomial.Existence.Disc

/-!
# Matching the rim ends of the diagrams in a skein triple

Inside the disc of a skein triple, a crossed diagram consists of an over arc and an under arc,
while the smoothed diagram consists of two arcs that do not meet. Outside the disc all three
diagrams coincide as oriented pictures, which forces starting points to correspond to starting
points and end points to end points. Consequently each smoothed arc begins where one crossed arc
begins and finishes where the other one finishes. Moreover, passing from one crossed diagram to
the other exchanges the over arc with the under arc: if it did not, the count of the disc would
give both crossings the same sign.
-/

open Set Function Topology

namespace Khovanov.PlaneDiagram.sd

open sa

variable {D : PlaneDiagram} {D' : PlaneDiagram}
variable {K : Set (ℝ × ℝ)}

/-- The parameter interval of an arc in `K` is an exit interval for the interior of `K`. -/
lemma exitIvl_of_arc {i : Fin D.n} {p q : ℝ} (harc : D.IsArcIn K i p q) : ExitIvl D K i p q :=
  ⟨harc.1, harc.2.2.1.2, harc.2.2.2.1.2, harc.2.2.2.2.1⟩

/-- If the link takes the same value at inner parameters of two exit intervals, then the two
intervals start at one space point and end at one space point. -/
lemma ends_eq_of_meet {i j : Fin D.n} {p q p' q' s t : ℝ}
    (hI : ExitIvl D K i p q) (hJ : ExitIvl D K j p' q')
    (hsI : s ∈ Ioo p q) (htJ : t ∈ Ioo p' q') (hst : D.toFun i s = D.toFun j t) :
    D.toFun i p = D.toFun j p' ∧ D.toFun i q = D.toFun j q' := by
  obtain ⟨rfl, n, rfl⟩ := D.eq _ _ _ _ hst
  have hmem : s + n ∈ Ioo (p + n) (q + n) := ⟨by linarith [hsI.1], by linarith [hsI.2]⟩
  obtain ⟨rfl, rfl⟩ := (hI.shift n).eq hJ hmem htJ
  exact ⟨by rw [toFun_add_int], by rw [toFun_add_int]⟩

/-- Exit intervals with the same starting point in space have the same end point in space. -/
lemma end_eq_of_start {i j : Fin D.n} {p q p' q' : ℝ}
    (hI : ExitIvl D K i p q) (hJ : ExitIvl D K j p' q')
    (hstart : D.toFun i p = D.toFun j p') : D.toFun i q = D.toFun j q' := by
  obtain ⟨rfl, n, rfl⟩ := D.eq _ _ _ _ hstart
  have hlt : p < q' - n := by linarith [hJ.1]
  obtain ⟨r, hpr, hr⟩ := exists_between (lt_min hI.1 hlt)
  obtain ⟨hrq, hrq'⟩ := lt_min_iff.1 hr
  have hrI : r ∈ Ioo p q := ⟨hpr, hrq⟩
  have hrJ : r + n ∈ Ioo (p + n) q' := ⟨by linarith, by linarith⟩
  exact (ends_eq_of_meet hI hJ hrI hrJ (toFun_add_int D i r n).symm).2

/-- Let two links agree with orientations outside `K`. Then a point at which the first one goes
out of `K` cannot be a point at which the second one comes into the interior of `K`. -/
lemma ne_of_exit_entry (hagree : D'.orientedOutside K = D.orientedOutside K)
    {i : Fin D.n} {q η : ℝ} (hη : 0 < η) (hq : (D.toFun i q).1 ∉ interior K)
    (hleave : ∀ r ∈ Ioo q (q + η), (D.toFun i r).1 ∉ K)
    {j : Fin D'.n} {p θ : ℝ} (hθ : 0 < θ)
    (henter : ∀ r ∈ Ioo p (p + θ), (D'.toFun j r).1 ∈ interior K) :
    D'.toFun j p ≠ D.toFun i q := by
  intro hmeet
  obtain ⟨z, hqz, hzη⟩ := exists_between (show q < q + η by linarith)
  have hfree : ∀ u ∈ Icc q z, (D.toFun i u).1 ∉ interior K := by
    rintro u ⟨hqu, huz⟩ hu
    rcases hqu.eq_or_lt with rfl | hlt
    · exact hq hu
    · exact hleave u ⟨hlt, huz.trans_lt hzη⟩ (interior_subset hu)
  -- Follow the second link along the first one for a short while after the common point.
  obtain ⟨T, ψ, hψq, hψz, -, hmono, himg, hψ⟩ := SkeinGeo.matching hagree hqz.le hmeet hfree
  have hpT : p < T := hψq ▸ hψz ▸ hmono ⟨le_rfl, hqz.le⟩ ⟨hqz.le, le_rfl⟩ hqz
  have hpθ : p < p + θ := by linarith
  obtain ⟨v, hpv, hv⟩ := exists_between (lt_min hpT hpθ)
  obtain ⟨hvT, hvθ⟩ := lt_min_iff.1 hv
  have hvimg : v ∈ ψ '' Icc q z := himg.symm ▸ ⟨hpv.le, hvT.le⟩
  obtain ⟨u, hu, rfl⟩ := hvimg
  have hinside := henter _ ⟨hpv, hvθ⟩
  exact hfree u hu (hψ u hu ▸ hinside)

/-- If `K` has all its crossings in the interior, then two points of the link with the same
projection on the rim coincide. -/
lemma eq_of_rim (hinner : ∀ x ∈ D.crossings ∩ K, x ∈ interior K) (hcl : IsClosed K)
    {i j : Fin D.n} {p q : ℝ} (hpq : (D.toFun i p).1 = (D.toFun j q).1)
    (hrim : (D.toFun i p).1 ∈ frontier K) : D.toFun i p = D.toFun j q := by
  by_contra hne
  have hx : (D.toFun i p).1 ∈ D.crossings := ⟨i, j, p, q, rfl, hpq.symm, hne⟩
  exact hrim.2 (hinner _ ⟨hx, hcl.frontier_subset hrim⟩)

variable {c : Fin 2 → Fin D.n} {a : Fin 2 → ℝ} {b : Fin 2 → ℝ}
  {c' : Fin 2 → Fin D'.n} {a' : Fin 2 → ℝ} {b' : Fin 2 → ℝ}

/-- Every point of the picture on the rim of a layered disc is an end of some layer. -/
lemma rim_end (hlay : D.HasLayersIn K c a b) (hcl : IsClosed K)
    {x : ℝ × ℝ} (hx : x ∈ D.image) (hrim : x ∈ frontier K) :
    ∃ i, x = (D.toFun (c i) (a i)).1 ∨ x = (D.toFun (c i) (b i)).1 := by
  have hcover := hlay.2.1.subset ⟨hx, hcl.frontier_subset hrim⟩
  obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hcover
  obtain hlo | hhi | hmid := eq_endpoints_or_mem_Ioo_of_mem_Icc hs
  · exact ⟨i, Or.inl (by rw [hlo])⟩
  · exact ⟨i, Or.inr (by rw [hhi])⟩
  · exact (hrim.2 ((hlay.1 i).2.2.2.2.1 s hmid)).elim

/-- Only finitely many points of the picture lie on the rim of a layered disc. -/
lemma rim_finite (hlay : D.HasLayersIn K c a b) (hcl : IsClosed K) :
    (D.image ∩ frontier K).Finite := by
  have hends : (⋃ i : Fin 2,
      ({(D.toFun (c i) (a i)).1, (D.toFun (c i) (b i)).1} : Set (ℝ × ℝ))).Finite :=
    Set.finite_iUnion fun _ => Set.toFinite _
  exact hends.subset fun x hx => mem_iUnion.2 (rim_end hlay hcl hx.1 hx.2)

/-- For a short time after its end, the continuation of a layer avoids `K`. -/
lemma off_after (hlay : D.HasLayersIn K c a b) (hcl : IsClosed K)
    (hexits : RimExits D K) (i : Fin 2) :
    ∃ θ > 0, ∀ r ∈ Ioo (b i) (b i + θ), (D.toFun (c i) r).1 ∉ K := by
  have hI := exitIvl_of_arc (hlay.1 i)
  exact hI.beyond_right hcl (rim_finite hlay hcl) hexits

/-- Suppose `D` and `D'` agree with orientations outside `K`. Then any point of `D'` that projects
to the rim is the start or the end of a layer of `D`. -/
lemma rim_pt (hagree : D'.orientedOutside K = D.orientedOutside K) (hcl : IsClosed K)
    (hlay : D.HasLayersIn K c a b) (hinner : ∀ x ∈ D.crossings ∩ K, x ∈ interior K)
    {j : Fin D'.n} {p : ℝ} (hrim : (D'.toFun j p).1 ∈ frontier K) :
    ∃ i, D'.toFun j p = D.toFun (c i) (a i) ∨ D'.toFun j p = D.toFun (c i) (b i) := by
  obtain ⟨k, q, hkq, -⟩ := a5s.exists_of_oriented hagree (i := j) (t := p) hrim.2
  rw [← hkq] at hrim ⊢
  obtain ⟨i, hi⟩ := rim_end hlay hcl (mem_iUnion_of_mem k (mem_range_self q)) hrim
  exact ⟨i, hi.imp (fun h => eq_of_rim hinner hcl h hrim)
    (fun h => eq_of_rim hinner hcl h hrim)⟩

/-- Layers of `D'` start where layers of `D` start. -/
lemma start_match (hagree : D'.orientedOutside K = D.orientedOutside K) (hcl : IsClosed K)
    (hlay : D.HasLayersIn K c a b) (hinner : ∀ x ∈ D.crossings ∩ K, x ∈ interior K)
    (hexits : RimExits D K) (hlay' : D'.HasLayersIn K c' a' b') (i : Fin 2) :
    ∃ j, D'.toFun (c' i) (a' i) = D.toFun (c j) (a j) := by
  have harc := hlay'.1 i
  have henter : ∀ r ∈ Ioo (a' i) (a' i + (b' i - a' i)),
      (D'.toFun (c' i) r).1 ∈ interior K := by
    rw [add_sub_cancel]
    exact harc.2.2.2.2.1
  obtain ⟨j, hj⟩ := rim_pt hagree hcl hlay hinner harc.2.2.1
  obtain ⟨θ, hθ, hfree⟩ := off_after hlay hcl hexits j
  exact ⟨j, hj.resolve_right fun h =>
    ne_of_exit_entry hagree hθ (hlay.1 j).2.2.2.1.2 hfree (sub_pos.2 harc.1) henter h⟩

/-- Layers of `D'` end where layers of `D` end. -/
lemma end_match (hagree : D'.orientedOutside K = D.orientedOutside K) (hcl : IsClosed K)
    (hlay : D.HasLayersIn K c a b) (hinner : ∀ x ∈ D.crossings ∩ K, x ∈ interior K)
    (hlay' : D'.HasLayersIn K c' a' b') (hexits' : RimExits D' K) (i : Fin 2) :
    ∃ j, D'.toFun (c' i) (b' i) = D.toFun (c j) (b j) := by
  have hrim := (hlay'.1 i).2.2.2.1
  obtain ⟨θ, hθ, hfree⟩ := off_after hlay' hcl hexits' i
  obtain ⟨j, hj⟩ := rim_pt hagree hcl hlay hinner hrim
  have harc := hlay.1 j
  have henter : ∀ r ∈ Ioo (a j) (a j + (b j - a j)), (D.toFun (c j) r).1 ∈ interior K := by
    rw [add_sub_cancel]
    exact harc.2.2.2.2.1
  exact ⟨j, hj.resolve_left fun h =>
    ne_of_exit_entry hagree.symm hθ hrim.2 hfree (sub_pos.2 harc.1) henter h.symm⟩

/-- A crossing determines its upper point and its lower point in space. -/
lemma cross_eq {z : ℝ × ℝ} {o u o' u' : Fin D.n} {s t s' t' : ℝ}
    (hz : D.IsCrossing z o s u t) (hz' : D.IsCrossing z o' s' u' t') :
    D.toFun o' s' = D.toFun o s ∧ D.toFun u' t' = D.toFun u t := by
  have pick : ∀ k r, (D.toFun k r).1 = z →
      D.toFun k r = D.toFun o s ∨ D.toFun k r = D.toFun u t := by
    intro k r hr
    rcases D.no_triple k o u r s t (hr.trans hz.1.symm) (hr.trans hz.2.1.symm) with e | e | e
    · exact Or.inl e
    · exact Or.inr e
    · exact absurd (congrArg Prod.snd e) hz.2.2.ne'
  have hlt := hz'.2.2
  rcases pick o' s' hz'.1 with e | e
  · refine ⟨e, (pick u' t' hz'.2.1).resolve_left fun e' => ?_⟩
    rw [e, e'] at hlt
    exact lt_irrefl _ hlt
  · exfalso
    rcases pick u' t' hz'.2.1 with e' | e'
    · rw [e, e'] at hlt
      exact lt_asymm hlt hz.2.2
    · rw [e, e'] at hlt
      exact lt_irrefl _ hlt

/-- Shifting the parameter by an integer does not change the velocity. -/
lemma velocity_add_int (i : Fin D.n) (s : ℝ) (n : ℤ) :
    D.velocity i (s + n) = D.velocity i s := by
  simp only [sb.deriv_add_int, a5s.velocity_eq]

/-- Whichever parameters present a crossing, they compute its sign. -/
lemma sign_eq {z : ℝ × ℝ} {σ : SignType} (hσ : D.HasSign z σ)
    {o u : Fin D.n} {s t : ℝ} (hz : D.IsCrossing z o s u t) :
    D.crossingSign o s u t = σ := by
  obtain ⟨o₀, s₀, u₀, t₀, hz₀, rfl⟩ := hσ
  have hpts := cross_eq hz₀ hz
  obtain ⟨rfl, m, rfl⟩ := D.eq _ _ _ _ hpts.1.symm
  obtain ⟨rfl, n, rfl⟩ := D.eq _ _ _ _ hpts.2.symm
  unfold crossingSign
  simp only [velocity_add_int]

/-- Starting from an inner point of an exit interval, a leg reaches the rim at the end of the
interval lying in its direction. -/
lemma leg_end {i : Fin D.n} {p q r : ℝ} (hI : ExitIvl D K i p q) (hrI : r ∈ Ioo p q)
    {j : Fin D.n} {s : ℝ} (hsr : D.toFun j s = D.toFun i r)
    {σ : SignType} {x : ℝ × ℝ} (hleg : D.LegExit K j s σ x) :
    x = (D.toFun i q).1 ∧ σ = 1 ∨ x = (D.toFun i p).1 ∧ σ = -1 := by
  obtain ⟨rfl, n, rfl⟩ := D.eq _ _ _ _ hsr.symm
  obtain ⟨δ, hδ, hx, hxK, hstay⟩ := hleg
  obtain ⟨-, hp, hq, hpq⟩ := hI
  simp only [add_right_comm _ (n : ℝ), toFun_add_int] at hx hstay
  subst hx
  obtain rfl | rfl | rfl := σ.trichotomy <;>
    simp only [one_mul, zero_mul, neg_one_mul, add_zero, SignType.coe_neg_one,
      SignType.coe_zero, SignType.coe_one] at hxK hstay ⊢
  · -- The leg runs backwards.
    rcases lt_trichotomy (r + -δ) p with hlt | hend | hgt
    · exact (hp (by simpa using hstay (r - p) ⟨sub_pos.2 hrI.1, by linarith⟩)).elim
    · right
      exact ⟨by rw [hend], trivial⟩
    · exact (hxK (hpq _ ⟨hgt, by linarith [hrI.2]⟩)).elim
  · -- The leg does not move, so it never leaves the interior.
    exact (hxK (hpq r hrI)).elim
  · -- The leg runs forwards.
    rcases lt_trichotomy (r + δ) q with hlt | hend | hgt
    · exact (hxK (hpq _ ⟨by linarith [hrI.1], hlt⟩)).elim
    · left
      exact ⟨by rw [hend], trivial⟩
    · exact (hq (by simpa using hstay (q - r) ⟨sub_pos.2 hrI.2, by linarith⟩)).elim

/-- When the picture of two layers has four points on the rim, the four ends of the layers have
pairwise distinct projections. -/
lemma ends_ne {o u : Fin D.n} {s t s' t' : ℝ}
    (hlay : D.HasLayersIn K (m := 2) ![u, o] ![s', s] ![t', t]) (hcl : IsClosed K)
    (hfour : (D.image ∩ frontier K).ncard = 4) :
    (D.toFun o s).1 ≠ (D.toFun o t).1 ∧
      (D.toFun o s).1 ≠ (D.toFun u s').1 ∧
      (D.toFun o s).1 ≠ (D.toFun u t').1 ∧
      (D.toFun o t).1 ≠ (D.toFun u s').1 ∧
      (D.toFun o t).1 ≠ (D.toFun u t').1 ∧
      (D.toFun u s').1 ≠ (D.toFun u t').1 := by
  set g : Fin 4 → ℝ × ℝ :=
    ![(D.toFun o s).1, (D.toFun o t).1, (D.toFun u s').1, (D.toFun u t').1]
  -- The rim points are among the values of `g`, so `g` takes at least four values.
  have hvals : D.image ∩ frontier K ⊆
      ((Finset.univ.image g : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
    rintro x ⟨hx, hrim⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    obtain ⟨i, hi | hi⟩ := rim_end hlay hcl hx hrim <;> fin_cases i
    · exact ⟨2, hi.symm⟩
    · exact ⟨0, hi.symm⟩
    · exact ⟨3, hi.symm⟩
    · exact ⟨1, hi.symm⟩
  have hle := Set.ncard_le_ncard hvals (Finset.finite_toSet _)
  rw [hfour, Set.ncard_coe_finset] at hle
  have hcard : (Finset.univ.image g).card = (Finset.univ : Finset (Fin 4)).card :=
    le_antisymm Finset.card_image_le (by simpa using hle)
  have hne : ∀ m n : Fin 4, m ≠ n → g m ≠ g n := fun m n hmn hg =>
    hmn (Finset.card_image_iff.1 hcard (Finset.mem_coe.2 (Finset.mem_univ m))
      (Finset.mem_coe.2 (Finset.mem_univ n)) hg)
  exact ⟨hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide),
    hne 1 2 (by decide), hne 1 3 (by decide), hne 2 3 (by decide)⟩

/-- In the absence of crossings, the order of the two layers can be reversed. -/
lemma layered_swap (hlay : D.HasLayersIn K c a b)
    (hfree : D.crossings ∩ K = ∅) :
    D.HasLayersIn K
      ![c 1, c 0] ![a 1, a 0] ![b 1, b 0] := by
  refine ⟨Fin.forall_fin_two.2 ⟨hlay.1 1, hlay.1 0⟩, hlay.2.1.trans ?_,
    fun x hx => (hfree.subset hx).elim⟩
  ext x
  simp only [mem_iUnion, Fin.exists_fin_two]
  exact or_comm

/-- In the smoothed disc there are two arcs, each joining the start of one of the crossed arcs to
the end of the other one. -/
theorem zero_ends {S : PlaneDiagram} {z : ℝ × ℝ} {β : Bool}
    (hsmooth : D.IsSmoothingAt z β K S.image)
    (hout : S.orientedOutside K = D.orientedOutside K)
    {o : Fin D.n} {s : ℝ} {u : Fin D.n} {t s₀ s₁ t₀ t₁ : ℝ}
    (hz : D.IsCrossing z o s u t) (hs : s ∈ Ioo s₀ s₁) (ht : t ∈ Ioo t₀ t₁)
    (hlay : D.HasLayersIn K (m := 2) ![u, o] ![t₀, s₀] ![t₁, s₁]) :
    S.crossings ∩ K = ∅ ∧
      ∃ e f g, S.HasLayersIn K (m := 2) e f g ∧
        S.toFun (e 0) (f 0) = D.toFun o s₀ ∧
        S.toFun (e 0) (g 0) = D.toFun u t₁ ∧
        S.toFun (e 1) (f 1) = D.toFun u t₀ ∧
        S.toFun (e 1) (g 1) = D.toFun o s₁ := by
  have hclosed := isClosed_of_disc hsmooth.1
  have hexits := rimExits_of_smoothing hsmooth
  have hinner : ∀ x ∈ D.crossings ∩ K, x ∈ interior K := fun x hx => by
    rw [Set.mem_singleton_iff.1 (hsmooth.2.2.1.subset hx)]
    exact hsmooth.2.1
  obtain ⟨hIo, hIu⟩ : ExitIvl D K o s₀ s₁ ∧ ExitIvl D K u t₀ t₁ :=
    ⟨exitIvl_of_arc (hlay.1 1), exitIvl_of_arc (hlay.1 0)⟩
  obtain ⟨n₁, n₂, n₃, n₄, n₅, -⟩ := ends_ne hlay hclosed hsmooth.2.2.2.1
  obtain ⟨hfree, o', s', u', t', hz', X, Y, hlegs, e, f, g, hlay', hjoin⟩ :=
    zero_layered hsmooth hout
  have hsame := cross_eq hz hz'
  have hpos : (1 : SignType) ∈ ({1, -1} : Set SignType) := Or.inl rfl
  have hneg : (-1 : SignType) ∈ ({1, -1} : Set SignType) := Or.inr rfl
  -- The rim points reached by the legs of the crossing.
  have hlast : X 1 = (D.toFun o s₁).1 :=
    ((leg_end hIo hs hsame.1 (hlegs 1 hpos).1).resolve_right
      fun h => absurd h.2 (by decide)).1
  have hfirst : X (-1) = (D.toFun o s₀).1 :=
    ((leg_end hIo hs hsame.1 (hlegs (-1) hneg).1).resolve_left
      fun h => absurd h.2 (by decide)).1
  have hunder (ε : SignType) (hε : ε ∈ ({1, -1} : Set SignType)) :
      Y ε = (D.toFun u t₁).1 ∨ Y ε = (D.toFun u t₀).1 :=
    (leg_end hIu ht hsame.2 (hlegs ε hε).2).imp And.left And.left
  -- Because of the orientations, starts go to starts and ends go to ends.
  have hstart (l : Fin 2) :
      S.toFun (e l) (f l) = D.toFun u t₀ ∨ S.toFun (e l) (f l) = D.toFun o s₀ :=
    (Fin.exists_fin_two.1 (start_match hout hclosed hlay hinner hexits hlay' l) :)
  have hstop (l : Fin 2) :
      S.toFun (e l) (g l) = D.toFun u t₁ ∨ S.toFun (e l) (g l) = D.toFun o s₁ :=
    (Fin.exists_fin_two.1
      (end_match hout hclosed hlay hinner hlay' (rimExits_zero hsmooth hout) l) :)
  -- Layer `1` leaves from the start of the over arc.
  have lay₁ : S.toFun (e 1) (f 1) = D.toFun o s₀ ∧
      S.toFun (e 1) (g 1) = D.toFun u t₁ := by
    have hj := hjoin 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hfirst] at hj
    obtain ⟨hf, hg⟩ | ⟨hg, -⟩ := hj
    · refine ⟨(hstart 1).resolve_left fun h => n₂ (hf.symm.trans (congrArg Prod.fst h)),
        (hstop 1).resolve_right fun h => ?_⟩
      have hY := (congrArg Prod.fst h).symm.trans hg
      exact (hunder (-1) hneg).elim (fun k => n₅ (hY.trans k)) (fun k => n₄ (hY.trans k))
    · exfalso
      exact (hstop 1).elim (fun h => n₃ (hg.symm.trans (congrArg Prod.fst h)))
        (fun h => n₁ (hg.symm.trans (congrArg Prod.fst h)))
  -- Layer `0` arrives at the end of the over arc.
  have lay₀ : S.toFun (e 0) (f 0) = D.toFun u t₀ ∧
      S.toFun (e 0) (g 0) = D.toFun o s₁ := by
    have hj := hjoin 0
    simp only [Matrix.cons_val_zero, hlast] at hj
    obtain ⟨hf, -⟩ | ⟨hg, hf⟩ := hj
    · exfalso
      exact (hstart 0).elim (fun h => n₄ (hf.symm.trans (congrArg Prod.fst h)))
        (fun h => n₁ ((congrArg Prod.fst h).symm.trans hf))
    · refine ⟨(hstart 0).resolve_right fun h => ?_,
        (hstop 0).resolve_left fun h => n₅ (hg.symm.trans (congrArg Prod.fst h))⟩
      have hY := (congrArg Prod.fst h).symm.trans hf
      exact (hunder 1 hpos).elim (fun k => n₃ (hY.trans k)) (fun k => n₂ (hY.trans k))
  refine ⟨hfree, ![e 1, e 0], ![f 1, f 0], ![g 1, g 0], ?_,
    lay₁.1, lay₁.2, lay₀.1, lay₀.2⟩
  exact layered_swap hlay' hfree

/-- The planar arc of the disc given by an arc of the diagram in `K`, to which the count of
crossings applies. -/
def arc (E : PlaneDiagram) {i : Fin E.n} {p q : ℝ}
    (harc : E.IsArcIn K i p q) : A3P.Arc K where
  f r := (E.toFun i r).1
  a := p
  b := q
  lt := harc.1
  cont := cont E i
  corners := ∅
  smooth := fun _ _ =>
    ((E.smooth i).fst.of_le (by simp)).contDiffAt
  start := harc.2.2.1
  stop := harc.2.2.2.1
  inside := harc.2.2.2.2.1

/-- For two arcs of this kind, the sign at a pair of parameters is the crossing sign in the
diagram. -/
lemma sgn_arc {o u : Fin D.n} {s₀ s₁ t₀ t₁ : ℝ}
    (ho : D.IsArcIn K o s₀ s₁) (hu : D.IsArcIn K u t₀ t₁) (s t : ℝ) :
    A3P.sgn (arc D ho) (arc D hu) (s, t) = (D.crossingSign o s u t : ℤ) :=
  rfl

/-- A point of an arc that is not interior to `K` is one of the two ends of the arc. -/
lemma mem_ends {i : Fin D.n} {p q r : ℝ} (harc : D.IsArcIn K i p q)
    (hr : r ∈ Icc p q) (hout : (D.toFun i r).1 ∉ interior K) :
    (D.toFun i r).1 ∈ ({(arc D harc).src, (arc D harc).tgt} : Set (ℝ × ℝ)) := by
  rcases hr.1.eq_or_lt with rfl | hlo
  · exact Or.inl rfl
  rcases hr.2.eq_or_lt with rfl | hhi
  · exact Or.inr rfl
  exact absurd (harc.2.2.2.2.1 r ⟨hlo, hhi⟩) hout

/-- If `K` contains a single crossing, the over and the under arc meet there and nowhere else. -/
lemma cross_arc {z : ℝ × ℝ} (hone : D.crossings ∩ K = {z})
    {o u : Fin D.n} {s t s₀ s₁ t₀ t₁ : ℝ}
    (hz : D.IsCrossing z o s u t) (hs : s ∈ Ioo s₀ s₁) (ht : t ∈ Ioo t₀ t₁)
    (ho : D.IsArcIn K o s₀ s₁) (hu : D.IsArcIn K u t₀ t₁)
    (hapart : A3P.EndsApart (arc D ho) (arc D hu)) :
    A3P.cross (arc D ho) (arc D hu) = {(s, t)} := by
  have hdisj := Set.disjoint_left.1 hapart
  have key : ∀ v ∈ Icc s₀ s₁, ∀ w ∈ Icc t₀ t₁,
      (D.toFun o v).1 = (D.toFun u w).1 → v = s ∧ w = t := by
    intro v hv w hw hvw
    -- A common point on the rim would be a common end.
    have hin : (D.toFun o v).1 ∈ interior K := by
      by_contra hout
      have hmem := mem_ends hu hw (by rwa [← hvw])
      rw [← hvw] at hmem
      exact hdisj (mem_ends ho hv hout) hmem
    have hin' : (D.toFun u w).1 ∈ interior K := by rwa [← hvw]
    -- Arcs meeting in space would have a common start.
    have hne : D.toFun o v ≠ D.toFun u w := by
      intro hmeet
      have hIo := exitIvl_of_arc ho
      have hIu := exitIvl_of_arc hu
      have hstart := congrArg Prod.fst
        (ends_eq_of_meet hIo hIu (hIo.mem_Ioo hv hin) (hIu.mem_Ioo hw hin') hmeet).1
      exact hdisj (mem_ends ho (left_mem_Icc.2 ho.1.le) ho.2.2.1.2) (Or.inl hstart)
    have hvz : (D.toFun o v).1 = z :=
      hone.subset ⟨⟨o, u, v, w, rfl, hvw.symm, hne⟩, interior_subset hin⟩
    exact ⟨ho.2.2.2.2.2 hv (Ioo_subset_Icc_self hs) (hvz.trans hz.1.symm),
      hu.2.2.2.2.2 hw (Ioo_subset_Icc_self ht) ((hvw.symm.trans hvz).trans hz.2.1.symm)⟩
  rw [Set.eq_singleton_iff_unique_mem]
  refine ⟨⟨Ioo_subset_Icc_self hs, Ioo_subset_Icc_self ht, hz.1.trans hz.2.1.symm⟩, ?_⟩
  rintro ⟨v, w⟩ ⟨hv, hw, hvw⟩
  have hboth := key v hv w hw hvw
  rw [hboth.1, hboth.2]

/-- The over and the under arc cross transversely at their only common point. -/
lemma transverse_arc {z : ℝ × ℝ} {o u : Fin D.n} {s t s₀ s₁ t₀ t₁ : ℝ}
    (hz : D.IsCrossing z o s u t)
    (ho : D.IsArcIn K o s₀ s₁) (hu : D.IsArcIn K u t₀ t₁)
    (honly : A3P.cross (arc D ho) (arc D hu) = {(s, t)}) :
    A3P.Transverse (arc D ho) (arc D hu) := by
  intro r hr
  obtain rfl : r = (s, t) := honly.subset hr
  refine ⟨Finset.notMem_empty s, Finset.notMem_empty t, ?_⟩
  exact D.transverse o u s t (hz.1.trans hz.2.1.symm)
    (fun h => hz.2.2.ne' (congrArg Prod.snd h))

end Khovanov.PlaneDiagram.sd

namespace Khovanov.PlaneDiagram.SkeinGeo

open sa sd

/-- How the ends correspond in a skein triple: passing from the positive to the negative diagram
exchanges the over arc with the under arc, and each arc of the smoothing goes from the start of
one crossed arc to the end of the other. -/
theorem ends_of_skein {B : Set (ℝ × ℝ)} {z : ℝ × ℝ} {P N S : PlaneDiagram}
    (htriple : IsSkeinTriple B z P N S)
    {o : Fin P.n} {s : ℝ} {u : Fin P.n} {t s₀ s₁ t₀ t₁ : ℝ}
    (hz : P.IsCrossing z o s u t) (hs : s ∈ Ioo s₀ s₁) (ht : t ∈ Ioo t₀ t₁)
    (hlay : P.HasLayersIn B (m := 2) ![u, o] ![t₀, s₀] ![t₁, s₁])
    {o' : Fin N.n} {s' : ℝ} {u' : Fin N.n} {t' s₀' s₁' t₀' t₁' : ℝ}
    (hz' : N.IsCrossing z o' s' u' t') (hs' : s' ∈ Ioo s₀' s₁') (ht' : t' ∈ Ioo t₀' t₁')
    (hlay' : N.HasLayersIn B (m := 2) ![u', o'] ![t₀', s₀'] ![t₁', s₁']) :
    (N.toFun u' t₀' = P.toFun o s₀ ∧
      N.toFun u' t₁' = P.toFun o s₁ ∧
      N.toFun o' s₀' = P.toFun u t₀ ∧
      N.toFun o' s₁' = P.toFun u t₁) ∧
    S.crossings ∩ B = ∅ ∧
      ∃ e f g, S.HasLayersIn B (m := 2) e f g ∧
        S.toFun (e 0) (f 0) = P.toFun o s₀ ∧
        S.toFun (e 0) (g 0) = P.toFun u t₁ ∧
        S.toFun (e 1) (f 1) = P.toFun u t₀ ∧
        S.toFun (e 1) (g 1) = P.toFun o s₁ := by
  obtain ⟨hNP, hSP, hsgnP, hsgnN, hsmP, hsmN⟩ := htriple
  have hclosed := isClosed_of_disc hsmP.1
  have hexits := rimExits_of_smoothing hsmP
  have hinner : ∀ x ∈ P.crossings ∩ B, x ∈ interior B := fun x hx => by
    rw [Set.mem_singleton_iff.1 (hsmP.2.2.1.subset hx)]
    exact hsmP.2.1
  obtain ⟨-, n₂, n₃, n₄, n₅, -⟩ := ends_ne hlay hclosed hsmP.2.2.2.1
  obtain ⟨-, m₂, m₃, m₄, m₅, -⟩ := ends_ne hlay' hclosed hsmN.2.2.2.1
  -- Describe the smoothing twice, once from each crossed diagram.
  obtain ⟨hfree, e, f, g, hlayS, hf₀, hg₀, hf₁, hg₁⟩ := zero_ends hsmP hSP hz hs ht hlay
  obtain ⟨-, e', f', g', hlayS', hf', hg', -, -⟩ :=
    zero_ends hsmN (hSP.trans hNP.symm) hz' hs' ht' hlay'
  refine And.intro ?_ ⟨hfree, e, f, g, hlayS, hf₀, hg₀, hf₁, hg₁⟩
  have hstartO : N.toFun o' s₀' = P.toFun u t₀ ∨ N.toFun o' s₀' = P.toFun o s₀ :=
    (Fin.exists_fin_two.1 (start_match hNP hclosed hlay hinner hexits hlay' 1) :)
  have hstartU : N.toFun u' t₀' = P.toFun u t₀ ∨ N.toFun u' t₀' = P.toFun o s₀ :=
    (Fin.exists_fin_two.1 (start_match hNP hclosed hlay hinner hexits hlay' 0) :)
  have hstopO : N.toFun o' s₁' = P.toFun u t₁ ∨ N.toFun o' s₁' = P.toFun o s₁ :=
    (Fin.exists_fin_two.1
      (end_match hNP hclosed hlay hinner hlay' (rimExits_of_smoothing hsmN) 1) :)
  have hfollow (l : Fin 2) (h : S.toFun (e' 0) (f' 0) = S.toFun (e l) (f l)) :
      S.toFun (e' 0) (g' 0) = S.toFun (e l) (g l) :=
    end_eq_of_start (exitIvl_of_arc (hlayS'.1 0)) (exitIvl_of_arc (hlayS.1 l)) h
  obtain hO₀ | hO₀ := hstartO
  · -- The over arc of `N` starts with the under arc of `P`: the two arcs are exchanged.
    have hU₁ : N.toFun u' t₁' = P.toFun o s₁ :=
      calc
        N.toFun u' t₁' = S.toFun (e' 0) (g' 0) := hg'.symm
        _ = S.toFun (e 1) (g 1) := hfollow 1 (hf'.trans (hO₀.trans hf₁.symm))
        _ = P.toFun o s₁ := hg₁
    refine ⟨hstartU.resolve_left fun h => ?_, hU₁, hO₀, hstopO.resolve_right fun h => ?_⟩
    · exact m₂ (congrArg Prod.fst (hO₀.trans h.symm))
    · exact m₅ (congrArg Prod.fst (h.trans hU₁.symm))
  · -- Otherwise all ends agree, and the count of the disc gives both crossings one sign.
    exfalso
    have hU₁ : N.toFun u' t₁' = P.toFun u t₁ :=
      calc
        N.toFun u' t₁' = S.toFun (e' 0) (g' 0) := hg'.symm
        _ = S.toFun (e 0) (g 0) := hfollow 0 (hf'.trans (hO₀.trans hf₀.symm))
        _ = P.toFun u t₁ := hg₀
    have hU₀ : N.toFun u' t₀' = P.toFun u t₀ :=
      hstartU.resolve_right fun h => m₂ (congrArg Prod.fst (hO₀.trans h.symm))
    have hO₁ : N.toFun o' s₁' = P.toFun o s₁ :=
      hstopO.resolve_left fun h => m₅ (congrArg Prod.fst (h.trans hU₁.symm))
    have overP : P.IsArcIn B o s₀ s₁ := hlay.1 1
    have underP : P.IsArcIn B u t₀ t₁ := hlay.1 0
    have overN : N.IsArcIn B o' s₀' s₁' := hlay'.1 1
    have underN : N.IsArcIn B u' t₀' t₁' := hlay'.1 0
    have apartP : A3P.EndsApart (arc P overP) (arc P underP) := by
      refine Set.disjoint_left.2 ?_
      rintro _ (rfl | rfl) (h | h)
      exacts [n₂ h, n₃ h, n₄ h, n₅ h]
    have apartN : A3P.EndsApart (arc N overN) (arc N underN) := by
      refine Set.disjoint_left.2 ?_
      rintro _ (rfl | rfl) (h | h)
      exacts [m₂ h, m₃ h, m₄ h, m₅ h]
    have onlyP := cross_arc hsmP.2.2.1 hz hs ht overP underP apartP
    have onlyN := cross_arc hsmN.2.2.1 hz' hs' ht' overN underN apartN
    have hcount := A3P.sgn_single_eq (A3P.count_law hsmP.1)
      (transverse_arc hz overP underP onlyP) (transverse_arc hz' overN underN onlyN) apartP
      ⟨congrArg Prod.fst hO₀.symm, congrArg Prod.fst hO₁.symm⟩
      ⟨congrArg Prod.fst hU₀.symm, congrArg Prod.fst hU₁.symm⟩ onlyP onlyN
    rw [sgn_arc, sgn_arc, sign_eq hsgnP hz, sign_eq hsgnN hz'] at hcount
    simp at hcount

end Khovanov.PlaneDiagram.SkeinGeo
