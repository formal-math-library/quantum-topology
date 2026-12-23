import Canon.Bordism.Higher.Structured
import Canon.Lemmas.Bordism.Higher.CircleBordism
import Canon.Lemmas.Bordism.Higher.FramedIntervalProduct
import Canon.Lemmas.Bordism.Higher.SmoothCurve
import Canon.Lemmas.Links2.BordismFamily.StableCut
import Canon.Published2.IndexFiltration.Noncritical

/-!
# Tests for the bottom stage of the index filtration

The stage is closed under the maps between the levels and under disjoint unions.  With one interval
in the last direction every bordism belongs to it.  The product of a bordism with an open interval
belongs to it, and the circle does not.  A bordism in one direction that belongs to it meets every
level.  For bordisms with a structure the condition is read off the graph of the structure.
-/

namespace Published2.IndexFiltration.NoncriticalTests

open Bundle CategoryTheory HigherBord Opposite Published2.BordismFamily Simplicial

open scoped ContDiff Topology

variable {r n d l m m' : ℕ} {k : Fin (d + 1) → ℕ} {K K' : (Fin (d + 1) → SimplexCategory)ᵒᵖ}
  {L : SimplexCategoryᵒᵖ}

/-- The condition does not depend on the room: for every embedding of an entry in some
`ℝ^r × ℝ^(d+1)` the last time is a submersion on each bordism of the family. -/
theorem mem_iff (p : (((PBordGamma n (d + 1)).obj m).obj K).obj L) :
    p ∈ (noncritical n d m K).obj L ↔
      ∀ (β : Fin m) (r : ℕ) (σ : PBordSimplex r n (d + 1) (fun i => (K.unop i).len) L.unop.len),
        Total.toInf '' σ.M = PBordGamma.total p β →
          IsRegularCut σ.M {Fin.last d} fun _ _ => Set.univ := by
  constructor
  · intro hp β r σ hσ
    obtain ⟨r', τ, -, hM, hτ⟩ := hp β
    exact (isRegularCut_congr σ τ (hσ.trans hM.symm)).2 hτ
  · intro H β
    obtain ⟨⟨r, h⟩, -⟩ := p.2
    obtain ⟨σ, hI, hM⟩ := h β
    exact ⟨r, σ, hI, hM, H β r σ hM⟩

/-- The maps between the levels keep the stage: a part of a bordism without critical points, between
chosen intervals, has none. -/
theorem map_mem (g : K ⟶ K') {p : (((PBordGamma n (d + 1)).obj m).obj K).obj L}
    (hp : p ∈ (noncritical n d m K).obj L) :
    (((PBordGamma n (d + 1)).obj m).map g).app L p ∈ (noncritical n d m K').obj L := by
  intro β
  obtain ⟨r, σ, hI, hM, hσ⟩ := hp β
  refine ⟨r, σ.reindex fun i => (g.unop i).toOrderHom, ?_, ?_, fun x hx _ t => ?_⟩
  · exact funext fun i => congrArg (fun I => I.reindex (g.unop i).toOrderHom) (congrFun hI i)
  · refine (Total.toInf_image_inter σ.M _).trans ?_
    rw [hM, hI]
    rfl
  · obtain ⟨v, hv, hvt⟩ := hσ x hx.1 (fun _ => trivial) t
    exact ⟨v, (verticalSpace_inter_box σ.M _ hx.2).symm ▸ hv, hvt⟩

/-- The maps of Segal's category keep the stage: a disjoint union of bordisms without critical
points has none. -/
theorem map_gamma_mem (f : @Quiver.Hom HigherCat.SegalGamma _ m m')
    {p : (((PBordGamma n (d + 1)).obj m).obj K).obj L} (hp : p ∈ (noncritical n d m K).obj L) :
    (((PBordGamma n (d + 1)).map f).app K).app L p ∈ (noncritical n d m' K).obj L := by
  intro j
  obtain ⟨⟨r, h⟩, hdisj⟩ := p.2
  choose σ hI hM using h
  have hd : Pairwise (Function.onFun Disjoint
      fun β : {β : Fin m // f.hom.toFun β.succ = j.succ} => (σ β.1).M) := fun β β' hββ' =>
    Disjoint.of_image (f := Total.toInf) (by
      rw [hM, hM]
      exact hdisj fun h => hββ' (Subtype.ext h))
  obtain ⟨τ, hτI, hτM⟩ := PBordSimplex.exists_iUnion p.1.1
    (fun β : {β : Fin m // f.hom.toFun β.succ = j.succ} => σ β.1) (fun β => hI β.1) hd
  refine ⟨r, τ, hτI, ?_, fun x hx _ t => ?_⟩
  · rw [hτM, Set.image_iUnion, Set.iUnion_subtype]
    exact Set.iUnion₂_congr fun β _ => hM β
  · rw [hτM] at hx ⊢
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hx
    rw [PBordSimplex.verticalSpace_iUnion p.1.1 _ (fun β => hI β.1) hd β x hβ]
    exact (mem_iff p).1 hp β.1 r (σ β.1) (hM β.1) x hβ (fun _ => trivial) t

/-- With a single interval in the last direction, as for morphisms of lower dimension, every bordism
belongs to the stage. -/
theorem eq_top (hK : (K.unop (Fin.last d)).len = 0) : noncritical n d m K = ⊤ := by
  refine top_unique fun L p _ => (mem_iff p).2 fun β r σ _ x hx _ t => ?_
  have hlast : Fin.last (K.unop (Fin.last d)).len = 0 := Fin.ext (by simp [hK])
  have hbox := σ.subset_box x hx (Fin.last d)
  rw [hlast] at hbox
  obtain ⟨hxM, c, F, -, hF, -, hsurj⟩ := σ.cut_submersive (Fin.last d) 0 x hx hbox.1.le hbox.2.le
  obtain ⟨e, he, hp⟩ := hsurj (fun _ => t ⟨Fin.last d, rfl⟩, 0) ⟨trivial, Submodule.zero_mem _⟩
  refine ⟨(e.1, e.2.1), ?_, fun i => ?_⟩
  · have h : ((e.1, e.2.1, 0) : Ambient r (d + 1) L.unop.len) = e :=
      Prod.ext rfl (Prod.ext rfl (congrArg Prod.snd hp).symm)
    change ((e.1, e.2.1, 0) : Ambient r (d + 1) L.unop.len) ∈ tangentSpace _ _
    rw [h, tangentSpace_eq_ker hF hxM]
    exact he
  · obtain ⟨i, rfl⟩ := i
    exact congrFun (congrArg Prod.fst hp) ⟨Fin.last d, le_rfl⟩

/-- The `1`-tuple of a family of bordisms. -/
def single (σ : PBordSimplex r n (d + 1) k l) :
    (((PBordGamma n (d + 1)).obj (1 : ℕ)).obj (op fun i => ⦋k i⦌)).obj (op ⦋l⦌) :=
  ⟨(σ.I, fun _ => Total.toInf '' σ.M), ⟨r, fun _ => ⟨σ, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- The circle does not belong to the stage: its height has critical points. -/
theorem circle_notMem : single PBordSimplex.circle ∉ (noncritical 1 0 1 _).obj _ := by
  intro h
  let x : Total 1 1 0 := (fun _ => 0, fun _ => 3 / 8, ExtSimplex.vertex 0)
  have hx : x ∈ circleSet := by
    change (0 : ℝ) ^ 2 + (3 / 8 - 1 / 2) ^ 2 = 1 / 64
    norm_num
  obtain ⟨v, hv, hvt⟩ := (mem_iff _).1 h 0 1 PBordSimplex.circle rfl x hx (fun _ => trivial) 1
  have h1 : v.2 0 = 1 := hvt ⟨0, rfl⟩
  have h2 : (0 : ℝ) * v.1 0 + (3 / 8 - 1 / 2) * v.2 0 = 0 := (mem_verticalSpace_circleSet hx v).1 hv
  rw [h1] at h2
  norm_num at h2

/-- The product of a family of bordisms with an open interval in the last direction belongs to the
stage. -/
theorem timesInterval_mem (σ : PBordSimplex r n d (fun i => k i.castSucc) l) {a b : ℝ}
    (hab : a < b) : single (σ.timesInterval a b hab) ∈ (noncritical (n + 1) d 1 _).obj _ := by
  refine fun _ => ⟨r, σ.timesInterval a b hab, rfl, rfl, fun x hx _ t => ?_⟩
  refine ⟨(0, Pi.single (Fin.last d) (t ⟨_, rfl⟩)), ?_, fun i => ?_⟩
  · refine (σ.mem_verticalSpace_timesInterval a b hab hx _).2 ?_
    convert Submodule.zero_mem _ using 1
    exact Prod.ext rfl (funext fun i => by simp [(Fin.castSucc_lt_last i).ne])
  · obtain ⟨i, rfl⟩ := i
    simp

/-- A bordism in one direction that belongs to the stage and is not empty meets every level between
its ends. -/
theorem exists_level_eq {k : Fin 1 → ℕ} (σ : PBordSimplex r n 1 k 0)
    (hσ : single σ ∈ (noncritical n 0 1 _).obj _) (hne : σ.M.Nonempty) {c : ℝ}
    (ha : (σ.I 0).a 0 (ExtSimplex.vertex 0) < c)
    (hb : c < (σ.I 0).b (Fin.last _) (ExtSimplex.vertex 0)) : ∃ x ∈ σ.M, x.2.1 0 = c := by
  have hs (s : ExtSimplex 0) : s = ExtSimplex.vertex 0 := Subsingleton.elim _ _
  let A : Set ℝ := (fun x : Total r 1 0 => x.2.1 0) '' σ.M
  have hopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, hv, hvt⟩ := (mem_iff _).1 hσ 0 r σ rfl x hx (fun _ => trivial) 1
    obtain ⟨hxM, c, F, -, hF, -⟩ := σ.submersion x hx
    obtain ⟨ε, hε, p, hp, hpM, hp0, hpv⟩ := (mem_tangentSpace_iff_exists_smooth_curve hF hxM _).1 hv
    have h0 : Set.Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.2 hε) hε
    let T : Ambient r 1 0 →L[ℝ] ℝ := (ContinuousLinearMap.proj 0).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
    have hT : HasStrictDerivAt (fun t => T (p t)) 1 0 := by
      have h := T.hasStrictFDerivAt.comp_hasStrictDerivAt 0
        ((hp.contDiffAt h0).hasStrictDerivAt (by simp))
      rw [hpv] at h
      exact h.congr_deriv (hvt ⟨0, rfl⟩)
    have h := hT.map_nhds_eq one_ne_zero
    rw [hp0] at h
    change A ∈ 𝓝 (T x.toAmbient)
    rw [← h]
    refine Filter.mem_map.2 ?_
    filter_upwards [h0] with t ht
    obtain ⟨y, hy, hyp⟩ := hpM t ht
    exact ⟨y, hy, congrArg T hyp⟩
  refine isPreconnected_Ioo.subset_of_closure_inter_subset hopen ?_ ?_ ⟨ha, hb⟩
  · obtain ⟨x, hx⟩ := hne
    have hbox := σ.subset_box x hx 0
    rw [hs x.2.2] at hbox
    exact ⟨_, hbox, x, hx, rfl⟩
  · rintro t ⟨htA, hta, htb⟩
    obtain ⟨a', ha, ha'⟩ := exists_between hta
    obtain ⟨b', hb', hb⟩ := exists_between htb
    let Q : Set ((Fin 1 → ℝ) × ExtSimplex 0) := Set.Icc (fun _ => a') (fun _ => b') ×ˢ Set.univ
    have hQ : IsCompact (σ.M ∩ Prod.snd ⁻¹' Q) := by
      refine σ.proper Q (fun q hq i => ?_) (isCompact_Icc.prod isCompact_univ)
      rw [Subsingleton.elim i 0, hs q.2]
      exact ⟨ha.trans_le (hq.1.1 0), (hq.1.2 0).trans_lt hb⟩
    have hcl := (hQ.image (f := fun x : Total r 1 0 => x.2.1 0) (by fun_prop)).isClosed
    have hsub : Set.Ioo a' b' ∩ A ⊆ (fun x : Total r 1 0 => x.2.1 0) '' (σ.M ∩ Prod.snd ⁻¹' Q) := by
      rintro _ ⟨ht, x, hx, rfl⟩
      exact ⟨x, ⟨hx, ⟨fun i => Subsingleton.elim i 0 ▸ ht.1.le,
        fun i => Subsingleton.elim i 0 ▸ ht.2.le⟩, trivial⟩, rfl⟩
    obtain ⟨x, hx, hxt⟩ := hcl.closure_subset_iff.2 hsub
      (isOpen_Ioo.inter_closure ⟨⟨ha', hb'⟩, htA⟩)
    exact ⟨x, hx.1, hxt⟩

section Structured

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The bordisms under a tuple of bordisms with a structure belong to the stage exactly when the
graph of each entry has, at each of its points, a vector with a non-zero component in the last
direction. -/
theorem forget_mem_iff (p : (((PBordStrGamma F E n (d + 1)).obj m).obj K).obj L) :
    (((PBordStrGamma.forget F E n (d + 1)).app m).app K).app L p ∈ (noncritical n d m K).obj L ↔
      ∀ β, ∀ z ∈ p.1.2 β, ∃ z' ∈ p.1.2 β, z'.1.1 = z.1.1 ∧ z'.1.2.2 (Fin.last d) ≠ 0 := by
  obtain ⟨⟨r, h⟩, -⟩ := p.2
  choose σ hI hG using h
  have hM (β : Fin m) : Total.toInf '' (σ β).M = PBordGamma.total
      ((((PBordStrGamma.forget F E n (d + 1)).app m).app K).app L p) β :=
    (σ β).image_graphInf.symm.trans (congrArg _ (hG β))
  constructor
  · rintro H β z hz
    rw [← hG] at hz ⊢
    obtain ⟨⟨⟨x, u⟩, hx, hu⟩, rfl⟩ := hz
    obtain ⟨v, hv, hvt⟩ := (mem_iff _).1 H β r (σ β).toPBordSimplex (hM β) x hx (fun _ => trivial) 1
    exact ⟨_, ⟨⟨(x, v), hx, hv⟩, rfl⟩, rfl, (hvt ⟨_, rfl⟩).trans_ne one_ne_zero⟩
  · intro H β
    refine ⟨r, (σ β).toPBordSimplex, hI β, hM β, fun x hx _ t => ?_⟩
    have hz := (hG β).subset ⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, rfl⟩
    obtain ⟨z', hz', hzx, hzv⟩ := H β _ hz
    rw [← hG] at hz'
    obtain ⟨⟨⟨y, u⟩, hy, hu⟩, rfl⟩ := hz'
    obtain rfl : y = x := Total.toInf_injective hzx
    refine ⟨(t ⟨_, rfl⟩ / u.2 (Fin.last d)) • u, Submodule.smul_mem _ _ hu, fun i => ?_⟩
    obtain ⟨i, rfl⟩ := i
    exact div_mul_cancel₀ _ hzv

end Structured

end Published2.IndexFiltration.NoncriticalTests
