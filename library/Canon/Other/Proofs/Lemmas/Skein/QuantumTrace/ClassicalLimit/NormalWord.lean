import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.BandCoord
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.HitPieces
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.NormalMulticurves.Position
import Canon.Other.Proofs.Skein.QuantumTrace.NormalPosition

/-!
# The words of the components of a normal link

Each component of a link in normal position with respect to an ideal triangulation reads a word
of passages through faces without U-turns.

## Main results

* `Canon.IdealTriangulation.IsTransverseToEdges.crossesAt`
* `Canon.IdealTriangulation.IsNormal.exists_readsWord`
-/

noncomputable section

open Set Filter Topology Function Module
open scoped Manifold ContDiff

namespace Canon.IdealTriangulation

variable {S : MarkedSurface} {T : IdealTriangulation S}

/-- A function that vanishes with non-zero derivative changes sign. -/
lemma eventually_signs_of_hasDerivAt {c : ℝ → ℝ} {t d : ℝ} (h : HasDerivAt c d t) (h0 : c t = 0)
    (hd : 0 < d) : (∀ᶠ u in 𝓝[<] t, c u < 0) ∧ ∀ᶠ u in 𝓝[>] t, 0 < c u := by
  have hs := (hasDerivAt_iff_tendsto_slope.1 h).eventually (lt_mem_nhds hd)
  constructor
  · filter_upwards [hs.filter_mono (nhdsWithin_mono t fun u hu => ne_of_lt hu),
      self_mem_nhdsWithin] with u hu hu'
    rw [slope_def_field, h0, sub_zero, div_pos_iff] at hu
    rcases hu with ⟨-, hu⟩ | ⟨hu, -⟩
    · exact absurd hu (sub_neg.2 hu').not_gt
    · exact hu
  · filter_upwards [hs.filter_mono (nhdsWithin_mono t fun u hu => ne_of_gt hu),
      self_mem_nhdsWithin] with u hu hu'
    rw [slope_def_field, h0, sub_zero, div_pos_iff] at hu
    rcases hu with ⟨hu, -⟩ | ⟨-, hu⟩
    · exact hu
    · exact absurd hu (sub_pos.2 hu').not_gt

/-- At a transverse crossing a smooth curve passes from the sector of one side of the edge to that
of the other. -/
theorem crossesAt_of_crossesTransversally {γ : ℝ → S.carrier} {t : ℝ} {p : Fin T.numFaces × Fin 3}
    (hγ : ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) 1 γ t) (hint : (T.edge (T.side p.1 p.2)).IsInterior)
    (h : T.CrossesTransversally γ t (T.side p.1 p.2)) : T.CrossesAt γ t := by
  obtain ⟨B, -⟩ := T.exists_sideBand hint isOpen_univ (subset_univ _)
  obtain ⟨s, hs, he, -⟩ := id h
  have hmem : γ t ∈ (T.edge (T.side p.1 p.2)).inner := ⟨s, hs, he⟩
  have hin : γ t ∈ range B.toFun := by
    rw [← B.range_line] at hmem
    obtain ⟨s, hs⟩ := hmem
    exact ⟨_, hs⟩
  obtain ⟨h0, h2⟩ := (B.crossesTransversally_iff hγ hin).1 h
  have hd : DifferentiableAt ℝ (B.coord ∘ γ) t :=
    ((((B.contMDiffAt_coord hin).of_le (by simp)).comp t hγ).contDiffAt).differentiableAt (by simp)
  have h1 : HasDerivAt (fun u => (B.coord (γ u)).2) (deriv (B.coord ∘ γ) t).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  obtain ⟨a, b, hab, hset⟩ := Set.ncard_eq_two.1 (T.ncard_interior _ hint)
  have hp : p = a ∨ p = b := (Set.ext_iff.1 hset p).1 rfl
  obtain ⟨q, hqp, hq, huniq⟩ : ∃ q, q ≠ p ∧ T.side q.1 q.2 = T.side p.1 p.2 ∧
      ∀ r : Fin T.numFaces × Fin 3, r ≠ p → T.side r.1 r.2 = T.side p.1 p.2 → r = q := by
    rcases hp with rfl | rfl
    · exact ⟨b, hab.symm, (Set.ext_iff.1 hset b).2 (.inr rfl), fun r hr hrs =>
        ((Set.ext_iff.1 hset r).1 hrs).resolve_left hr⟩
    · exact ⟨a, hab, (Set.ext_iff.1 hset a).2 (.inl rfl), fun r hr hrs =>
        ((Set.ext_iff.1 hset r).1 hrs).resolve_right hr⟩
  have hup : ∀ l : Filter ℝ, l ≤ 𝓝 t → (∀ᶠ u in l, 0 < (B.coord (γ u)).2) →
      ∀ᶠ u in l, γ u ∈ T.face p.1 '' stdTriangleSector p.2 := fun l hl hev => by
    filter_upwards [hev, (B.eventually_toFun_coord hγ.continuousAt hin).filter_mono hl] with u hu e
    exact e ▸ B.upper _ hu
  have hlow : ∀ l : Filter ℝ, l ≤ 𝓝 t → (∀ᶠ u in l, (B.coord (γ u)).2 < 0) →
      ∀ᶠ u in l, γ u ∈ T.face q.1 '' stdTriangleSector q.2 := fun l hl hev => by
    filter_upwards [hev, (B.eventually_toFun_coord hγ.continuousAt hin).filter_mono hl] with u hu e
    obtain ⟨r, hr, hrs, hmem⟩ := B.lower _ hu
    rw [huniq r hr hrs, e] at hmem
    exact hmem
  rcases lt_or_gt_of_ne h2 with hneg | hpos
  · obtain ⟨hl, hr⟩ := eventually_signs_of_hasDerivAt h1.neg (by simp [h0]) (neg_pos.2 hneg)
    refine ⟨p, q, hqp.symm, hq.symm, hmem, hup _ nhdsWithin_le_nhds ?_,
      hlow _ nhdsWithin_le_nhds ?_⟩
    · exact hl.mono fun u hu => by simpa using hu
    · exact hr.mono fun u hu => by simpa using hu
  · obtain ⟨hl, hr⟩ := eventually_signs_of_hasDerivAt h1 h0 hpos
    exact ⟨q, p, hqp, hq, hq ▸ hmem, hlow _ nhdsWithin_le_nhds hl,
      hup _ nhdsWithin_le_nhds hr⟩

/-- Between two crossings off the skeleton a path lifts to one triangle, from the side by whose
sector it leaves the first crossing to that by whose sector it comes to the second. -/
theorem exists_lift_between_crossings {γ : ℝ → S.carrier} {u v : ℝ}
    (hγ : ContinuousOn γ (Icc u v)) (huv : u < v) (hd : ∀ s ∈ Ioo u v, γ s ∉ T.skeleton)
    (hu : T.CrossesAt γ u) (hv : T.CrossesAt γ v) :
    ∃ (f : Fin T.numFaces) (k k' : Fin 3) (z : ℝ → EuclideanSpace ℝ (Fin 2)),
      ContinuousOn z (Icc u v) ∧ MapsTo z (Ioo u v) stdTriangleInterior ∧
      (∀ s ∈ Icc u v, T.face f (z s) = γ s) ∧
      z u ∈ stdTriangleSide k ∧ z v ∈ stdTriangleSide k' ∧
      (∀ᶠ s in 𝓝[>] u, γ s ∈ T.face f '' stdTriangleSector k) ∧
      ∀ᶠ s in 𝓝[<] v, γ s ∈ T.face f '' stdTriangleSector k' := by
  obtain ⟨f, g, hg, hmem⟩ :=
    T.exists_openTriangle_lift (hγ.mono Ioo_subset_Icc_self) huv hd
  obtain ⟨pu, qu, -, -, hinu, -, hru⟩ := hu
  obtain ⟨pv, qv, -, -, hinv, hlv, -⟩ := hv
  have hIu := Ioo_mem_nhdsGT huv
  have hIv := Ioo_mem_nhdsLT huv
  have hlim : ∀ {t : ℝ} {l : Filter ℝ}, t ∈ Icc u v → l ≤ 𝓝 t → Ioo u v ∈ l →
      Tendsto (fun s => T.face f (g s)) l (𝓝 (γ t)) := fun {t l} ht hl hI =>
    Tendsto.congr' (eventuallyEq_of_mem hI fun s hs => ((hmem s hs).2).symm)
      (Tendsto.mono_left (hγ t ht)
        (le_inf hl (le_principal_iff.2 (mem_of_superset hI Ioo_subset_Icc_self))))
  obtain ⟨w₀, hw₀⟩ := exists_tendsto_side hinu (mem_of_superset hIu fun s hs => (hmem s hs).1)
    (hlim (left_mem_Icc.2 huv.le) nhdsWithin_le_nhds hIu)
    (by filter_upwards [hru, hIu] with s hs hs'; rwa [(hmem s hs').2])
  obtain ⟨w₁, hw₁⟩ := exists_tendsto_side hinv (mem_of_superset hIv fun s hs => (hmem s hs).1)
    (hlim (right_mem_Icc.2 huv.le) nhdsWithin_le_nhds hIv)
    (by filter_upwards [hlv, hIv] with s hs hs'; rwa [(hmem s hs').2])
  obtain ⟨z, hz, hzI, hzT, hzγ⟩ := exists_triangle_lift_Icc hγ huv hg hmem hw₀ hw₁
  have key : ∀ {t : ℝ} {l : Filter ℝ} {e : Fin T.numEdges}, t ∈ Icc u v → l ≤ 𝓝 t → Ioo u v ∈ l →
      γ t ∈ (T.edge e).inner →
      ∃ k, z t ∈ stdTriangleSide k ∧ ∀ᶠ s in l, γ s ∈ T.face f '' stdTriangleSector k := by
    intro t l e ht hl hI he
    rw [← hzγ t ht] at he
    obtain ⟨k, hk, -⟩ := T.exists_side_of_face_mem_inner (hzT ht) he
    have h1 : Tendsto z l (𝓝 (z t)) := (hz t ht).mono_left
      (le_inf hl (le_principal_iff.2 (mem_of_superset hI Ioo_subset_Icc_self)))
    refine ⟨k, hk, ?_⟩
    filter_upwards [h1.eventually (eventually_mem_stdTriangleSector hk), hI] with s hs hs'
    exact ⟨z s, hs (hzI hs'), hzγ s (Ioo_subset_Icc_self hs')⟩
  obtain ⟨k, hk, hkg⟩ := key (left_mem_Icc.2 huv.le) nhdsWithin_le_nhds hIu hinu
  obtain ⟨k', hk', hk'g⟩ := key (right_mem_Icc.2 huv.le) nhdsWithin_le_nhds hIv hinv
  exact ⟨f, k, k', z, hz, hzI, hzγ, hk, hk', hkg, hk'g⟩

/-- Germs of a periodic curve at translated times agree. -/
lemma eventually_translate_iff {γ : ℝ → S.carrier} (hγ : Periodic γ 1) {t : ℝ} (A : Set S.carrier) :
    ((∀ᶠ s in 𝓝[>] (t + 1), γ s ∈ A) ↔ ∀ᶠ s in 𝓝[>] t, γ s ∈ A) ∧
      ((∀ᶠ s in 𝓝[<] (t + 1), γ s ∈ A) ↔ ∀ᶠ s in 𝓝[<] t, γ s ∈ A) := by
  have hgt : map (fun s => s + 1) (𝓝[>] t) = 𝓝[>] (t + 1) := by
    simp
  have hlt : map (fun s => s + 1) (𝓝[<] t) = 𝓝[<] (t + 1) := by
    simp
  constructor
  · rw [← hgt, eventually_map]
    simp [hγ _]
  · rw [← hlt, eventually_map]
    simp [hγ _]

variable {L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (S.punctured × openUnitInterval)}

/-- At each of its crossings the projection passes from side to side. -/
lemma IsTransverseToEdges.crossesAt (h : T.IsTransverseToEdges L) {i : Fin L.numComponents}
    {t : ℝ} {e : Fin T.numEdges} (he : surfaceCurve L i t ∈ (T.edge e).inner) :
    T.CrossesAt (surfaceCurve L i) t := by
  obtain ⟨p, rfl⟩ : ∃ p : Fin T.numFaces × Fin 3, T.side p.1 p.2 = e := T.exists_side_eq e
  exact crossesAt_of_crossesTransversally (((contMDiff_surfaceCurve i) t).of_le (by simp))
    (h.isInterior he) (h.transverse i t _ he)

open TriangleGluing in
/-- A component of a normal link reads a word without U-turns. -/
theorem IsNormal.exists_readsWord (h : T.IsNormal L) (i : Fin L.numComponents) :
    ∃ w : T.gluing.CrossingWord,
      T.ReadsWord (surfaceCurve L i) w ∧ ∀ p ∈ w.steps, p.turn ≠ .back := by
  classical
  set γ := surfaceCurve L i
  have hper : Periodic γ 1 := periodic_surfaceCurve i
  have hcont : Continuous γ := (contMDiff_surfaceCurve i).continuous
  have hsk : ∀ {t}, γ t ∈ T.skeleton → ∃ e, γ t ∈ (T.edge e).inner := fun {t} ht =>
    mem_iUnion.1 (ht.resolve_left (surfaceCurve_notMem_marked i t))
  have hint : ∀ (s : ℝ) (m : ℤ), γ (s + m) = γ s := fun s m => by
    have := hper.int_mul m s
    rwa [mul_one] at this
  -- the crossing times in one period
  obtain ⟨t₀, e₀, ht₀⟩ := h.meets_edge i
  obtain ⟨s, hs⟩ : ∃ s : Finset ℝ, ∀ t, t ∈ s ↔ t ∈ Ico t₀ (t₀ + 1) ∧ γ t ∈ T.skeleton := by
    have hfin := (h.finite_times i t₀ (t₀ + 1)).subset
      (show Ico t₀ (t₀ + 1) ∩ γ ⁻¹' T.skeleton ⊆ _ from
        inter_subset_inter_left _ Ico_subset_Icc_self)
    exact ⟨hfin.toFinset, fun t => by simp⟩
  have hs₀ : t₀ ∈ s :=
    (hs t₀).2 ⟨left_mem_Ico.2 (by simp), .inr (mem_iUnion.2 ⟨e₀, ht₀⟩)⟩
  obtain ⟨n, hn⟩ : ∃ n, s.card = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.2 ⟨t₀, hs₀⟩).ne'
  let τ : Fin (n + 1) ↪o ℝ := s.orderEmbOfFin hn
  have hτ : ∀ m, τ m ∈ Ico t₀ (t₀ + 1) ∧ γ (τ m) ∈ T.skeleton := fun m =>
    (hs _).1 (Finset.orderEmbOfFin_mem s hn m)
  let t : ℕ → ℝ := fun j => τ ⟨j % (n + 1), Nat.mod_lt _ n.succ_pos⟩ + (j / (n + 1) : ℕ)
  have htper : ∀ j, t (j + (n + 1)) = t j + 1 := fun j => by
    simp only [t, Nat.add_mod_right, Nat.add_div_right j n.succ_pos]
    push_cast
    ring
  have hstep : ∀ j, t j < t (j + 1) ∧ ∀ x, t j < x → x < t (j + 1) → γ x ∉ T.skeleton := by
    intro j
    set d := j / (n + 1)
    set m : Fin (n + 1) := ⟨j % (n + 1), Nat.mod_lt _ n.succ_pos⟩
    have hj : j = (n + 1) * d + m := (Nat.div_add_mod j (n + 1)).symm
    have htj : t j = τ m + d := rfl
    have hin : ∀ x : ℝ, τ m + d < x → γ x ∈ T.skeleton → x < t₀ + 1 + d →
        ∃ m', m < m' ∧ τ m' = x - d := fun x hx hxs hx' => by
      have hx0 : γ (x - d) ∈ T.skeleton := by
        rwa [show γ (x - d) = γ x by
          simpa [sub_eq_add_neg] using hint x (-(d : ℤ))]
      obtain ⟨m', hm'⟩ : x - d ∈ range τ := by
        rw [Finset.range_orderEmbOfFin]
        exact (hs _).2 ⟨⟨by linarith [(hτ m).1.1], by linarith⟩, hx0⟩
      exact ⟨m', τ.lt_iff_lt.1 (by rw [hm']; linarith), hm'⟩
    by_cases hlast : (m : ℕ) + 1 < n + 1
    · have htj' : t (j + 1) = τ ⟨m + 1, hlast⟩ + d := by
        have e1 : (j + 1) % (n + 1) = m + 1 := by
          rw [hj, add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hlast]
        have e2 : (j + 1) / (n + 1) = d := by
          rw [hj, add_assoc, Nat.mul_add_div n.succ_pos, Nat.div_eq_of_lt hlast, add_zero]
        simp only [t, e1, e2]
      refine ⟨by rw [htj, htj']; linarith [τ.strictMono (show m < ⟨m + 1, hlast⟩ from
        Fin.lt_def.2 (by simp))], fun x hx hx' hxs => ?_⟩
      rw [htj] at hx
      rw [htj'] at hx'
      obtain ⟨m', hm, hm'⟩ := hin x hx hxs (by linarith [(hτ ⟨m + 1, hlast⟩).1.2])
      have hle : (⟨m + 1, hlast⟩ : Fin (n + 1)) ≤ m' := Fin.lt_def.1 hm
      linarith [τ.monotone hle]
    · have hm : (m : ℕ) = n := by omega
      have htj' : t (j + 1) = τ 0 + d + 1 := by
        have e1 : (j + 1) % (n + 1) = 0 := by rw [hj, add_assoc, hm]; simp
        have e2 : (j + 1) / (n + 1) = d + 1 := by
          rw [hj, add_assoc, hm, Nat.mul_add_div n.succ_pos, Nat.div_self n.succ_pos]
        simp only [t, e1, e2, Fin.mk_zero']
        push_cast
        ring
      refine ⟨by rw [htj, htj']; linarith [(hτ m).1.2, (hτ 0).1.1], fun x hx hx' hxs => ?_⟩
      rw [htj] at hx
      rw [htj'] at hx'
      by_cases hc : x < t₀ + 1 + d
      · obtain ⟨m', hlt, -⟩ := hin x hx hxs hc
        rw [Fin.lt_def] at hlt
        omega
      · have hx0 : γ (x - d - 1) ∈ T.skeleton := by
          rwa [show γ (x - d - 1) = γ x by
            simpa [sub_eq_add_neg, add_assoc, add_comm] using hint x (-(d : ℤ) - 1)]
        obtain ⟨m', hm'⟩ : x - d - 1 ∈ range τ := by
          rw [Finset.range_orderEmbOfFin]
          exact (hs _).2 ⟨⟨by linarith, by linarith [(hτ 0).1.2]⟩, hx0⟩
        linarith [τ.monotone (Fin.zero_le m')]
  have hmono : StrictMono t := strictMono_nat_of_lt_succ fun j => (hstep j).1
  have hedge : ∀ j, ∃ e, γ (t j) ∈ (T.edge e).inner := fun j => hsk <| by
    show γ (_ + ((_ : ℕ) : ℝ)) ∈ _
    rw [← Int.cast_natCast (R := ℝ), hint]
    exact (hτ _).2
  have hcross : ∀ j, T.CrossesAt γ (t j) := fun j => h.crossesAt (hedge j).choose_spec
  -- the passages
  choose f k k' z hz hzI hzγ hzk hzk' hgr hgl using fun j =>
    exists_lift_between_crossings hcont.continuousOn (hstep j).1
      (fun x hx => (hstep j).2 x hx.1 hx.2) (hcross j) (hcross (j + 1))
  have hside : ∀ j x, x ∈ Icc (t j) (t (j + 1)) → ∀ c, z j x ∈ stdTriangleSide c →
      γ x ∈ (T.edge (T.side (f j) c)).inner :=
    fun j x hx c hc => hzγ j x hx ▸ (T.face_side (f j) c).mapsTo hc
  have hne : ∀ j, k' j ≠ k j := fun j e => by
    refine h.not_isBackArc i (t j) (t (j + 1)) (f j, k j) ⟨(hstep j).1,
      hside j _ (left_mem_Icc.2 (hstep j).1.le) _ (hzk j),
      hside j _ (right_mem_Icc.2 (hstep j).1.le) _ (e ▸ hzk' j),
      fun x hx => ⟨z j x, hzI j hx, hzγ j x (Ioo_subset_Icc_self hx)⟩, hgr j, ?_⟩
    exact e ▸ hgl j
  let step : ℕ → Step (Fin T.numFaces) := fun j =>
    ⟨(f j, k j), if k' j = k j + 2 then .left else .right, 1⟩
  have hexit : ∀ j, (step j).exit = (f j, k' j) := fun j => by
    simp only [step, Step.exit]
    split_ifs with hc
    · simp [Turn.exitSide, hc]
    · exact Prod.ext rfl
        ((show ∀ a b : Fin 3, b ≠ a → b ≠ a + 2 → a + 1 = b by decide) _ _ (hne j) hc)
  -- the sectors determine the sides
  have huniq : ∀ {l : Filter ℝ} [l.NeBot] {p q : Fin T.numFaces × Fin 3},
      (∀ᶠ x in l, γ x ∈ T.face p.1 '' stdTriangleSector p.2) →
      (∀ᶠ x in l, γ x ∈ T.face q.1 '' stdTriangleSector q.2) → p = q :=
    fun hp hq => by
      obtain ⟨x, hx, hx'⟩ := (hp.and hq).exists
      exact T.eq_of_mem_image_sector hx hx'
  have hsucc : ∀ j, T.side (f j) (k' j) = T.side (f (j + 1)) (k (j + 1)) ∧
      (f (j + 1), k (j + 1)) ≠ (f j, k' j) := fun j => by
    refine ⟨?_, ?_⟩
    · by_contra hc
      exact disjoint_left.1 (T.edge_disjoint hc)
        (hside j _ (right_mem_Icc.2 (hstep j).1.le) _ (hzk' j))
        (hside (j + 1) _ (left_mem_Icc.2 (hstep (j + 1)).1.le) _ (hzk (j + 1)))
    · obtain ⟨p, q, hpq, -, -, hp, hq⟩ := hcross (j + 1)
      rw [huniq (p := (f (j + 1), k (j + 1))) (hgr (j + 1)) hq,
        huniq (p := (f j, k' j)) (hgl j) hp]
      exact hpq.symm
  have hfk : ∀ j, (f (j + (n + 1)), k (j + (n + 1))) = (f j, k j) := fun j => by
    have := hgr (j + (n + 1))
    rw [htper j] at this
    exact huniq (p := (f (j + (n + 1)), k (j + (n + 1)))) (q := (f j, k j))
      ((eventually_translate_iff hper _).1.1 this) (hgr j)
  have hfk' : ∀ j, (f (j + (n + 1)), k' (j + (n + 1))) = (f j, k' j) := fun j => by
    have := hgl (j + (n + 1))
    rw [show j + (n + 1) + 1 = j + 1 + (n + 1) by omega, htper (j + 1)] at this
    exact huniq (p := (f (j + (n + 1)), k' (j + (n + 1)))) (q := (f j, k' j))
      ((eventually_translate_iff hper _).2.1 this) (hgl j)
  have hper' : ∀ j, step (j % (n + 1)) = step j := fun j => by
    have hp : Periodic step (n + 1) := fun j => by
      obtain ⟨hf, hk⟩ := Prod.ext_iff.1 (hfk j)
      have hk' := congrArg Prod.snd (hfk' j)
      simp only at hf hk hk'
      simp only [step, hf, hk, hk']
    exact hp.map_mod_nat j
  let w : T.gluing.CrossingWord :=
    { steps := List.ofFn fun m : Fin (n + 1) => step m
      steps_ne_nil := by simp
      glued := fun pq hpq => by
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hpq
        simp only [List.getElem_zip, List.getElem_rotate, List.length_ofFn, List.getElem_ofFn]
        rw [hper' (m + 1)]
        rw [hexit]
        exact hsucc m }
  have hlen : w.steps.length = n + 1 := List.length_ofFn
  refine ⟨w, ⟨hper, (contMDiff_surfaceCurve i).of_le (by simp), h.immersed i, t, hmono,
    fun j => by rw [hlen]; exact htper j, fun j => ?_⟩, fun p hp => ?_⟩
  · have e : ∀ hj : j % w.steps.length < w.steps.length, w.steps[j % w.steps.length] = step j :=
      fun hj => by simp only [w, List.getElem_ofFn, List.length_ofFn, hper']
    simp only [e]
    refine ⟨h.transverse i _ _ (hside j _ (left_mem_Icc.2 (hstep j).1.le) _ (hzk j)),
      z j, hz j, hzk j, (congrArg Prod.snd (hexit j)).symm ▸ hzk' j, hzI j, hzγ j, ?_, ?_, ?_, ?_⟩
    · intro hb
      simp only [step] at hb
      split_ifs at hb
    all_goals
      have hempty : doublePairs γ (t j) (t (j + 1)) = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 fun x ⟨h1, h2, h3, h4⟩ => ?_
        obtain ⟨-, m, hm⟩ := h.embedded i i x.1 x.2 h4
        have hle : t (j + 1) ≤ t j + 1 := htper j ▸ hmono.monotone (by omega)
        have hm0 : (0 : ℝ) < m := by linarith
        have hm1 : (m : ℝ) < 1 := by linarith
        norm_cast at hm0 hm1
        omega
      simp [hempty, step]
    split_ifs <;> rfl
  · obtain ⟨m, rfl⟩ := List.mem_ofFn.1 hp
    simp only [step, ne_eq]
    split_ifs <;> simp

end Canon.IdealTriangulation

end
