import Canon.TangleGeneral.DimensionZero.Proofs.Restriction
import Canon.TangleGeneral.Smoothing.Proofs.FaceExtension

/-!
# Smooth families of allowed functions over the extended simplices

At each point of the extended simplices of the simplices of a simplicial set let some functions on
a normed space be allowed.  The condition at a point only sees the functions near the slice over
it, is closed under combinations whose coefficients depend on the point, holds nearby, passes to
faces and degeneracies and is kept by extensions from the faces through the point.  If some
function is allowed at every point, the simplices with a smooth family of allowed functions map to
the simplicial set by a trivial fibration: partitions of unity on the simplices glue the local
choices and keep those given over the faces.

## Main definitions

* `TangleGeneral.Higher.IsSmoothOver u`: smoothness in the variable and the parameter.
* `TangleGeneral.Higher.IsFaceExtension b s₀ g`: an extension from the faces through a point.
* `TangleGeneral.Higher.AllowedFunctions K X F`: the conditions.
* `TangleGeneral.Higher.AllowedFunctions.decorated`: the simplices with a family, and `proj`.

## Main results

* `TangleGeneral.Higher.exists_isFaceExtension`: extensions from the faces exist.
* `TangleGeneral.Higher.AllowedFunctions.isWeakEquivalence_proj`: choosing is a weak equivalence.
-/

open CategoryTheory Simplicial Opposite Set Filter HigherBord
open scoped ContDiff Manifold Topology

noncomputable section

namespace TangleGeneral.Higher

variable {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {l m : ℕ}

/-- A function of a vector and a point of the extended simplex is smooth in both. -/
def IsSmoothOver (u : X × ExtSimplex l → F) : Prop :=
  ContDiff ℝ ∞ fun q : X × (Fin l → ℝ) ↦ u (q.1, (ExtSimplex.chart l).symm q.2)

/-- Such a function is smooth along smooth maps. -/
theorem IsSmoothOver.contDiff_comp {u : X × ExtSimplex l → F} (hu : IsSmoothOver u) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : E → X} {σ : E → ExtSimplex l}
    (hγ : ContDiff ℝ ∞ γ) (hσ : ContDiff ℝ ∞ fun e ↦ (σ e).1) :
    ContDiff ℝ ∞ fun e ↦ u (γ e, σ e) := by
  have hchart : ContDiff ℝ ∞ fun e ↦ ExtSimplex.chart l (σ e) :=
    contDiff_pi.2 fun i ↦ (contDiff_apply ℝ ℝ i.succ).comp hσ
  simpa [Function.comp_def] using hu.comp (hγ.prodMk hchart)

/-- Its slices are smooth. -/
theorem IsSmoothOver.contDiff_slice {u : X × ExtSimplex l → F} (hu : IsSmoothOver u)
    (s : ExtSimplex l) : ContDiff ℝ ∞ fun y ↦ u (y, s) :=
  hu.contDiff_comp contDiff_id contDiff_const

/-- Its pullbacks along the maps of extended simplices are smooth. -/
theorem IsSmoothOver.comp_map {u : X × ExtSimplex l → F} (hu : IsSmoothOver u)
    (f : Fin (m + 1) → Fin (l + 1)) :
    IsSmoothOver fun q : X × ExtSimplex m ↦ u (q.1, ExtSimplex.map f q.2) :=
  hu.contDiff_comp contDiff_fst
    (((ExtSimplex.pushforward f).contDiff.comp ExtSimplex.contDiff_chart_symm).comp contDiff_snd)

/-- Near the point the function is that given on each face, and it vanishes on a set of vectors
when the functions given on the faces through the point do so nearby. -/
structure IsFaceExtension (b : Fin (l + 2) → X × ExtSimplex l → F) (s₀ : ExtSimplex (l + 1))
    (g : X × ExtSimplex (l + 1) → F) : Prop where
  /-- It is the given function on the faces near the point. -/
  eq_face : ∀ᶠ s in 𝓝 s₀, ∀ j, s.1 j = 0 → ∀ y, g (y, s) = b j (y, ExtSimplex.faceProj j s)
  /-- It vanishes where the given functions vanish nearby. -/
  eq_zero : ∀ U : Set X,
    (∀ j, s₀.1 j = 0 → ∀ᶠ z in 𝓝 (ExtSimplex.faceProj j s₀), ∀ y ∈ U, b j (y, z) = 0) →
      ∀ᶠ s in 𝓝 s₀, ∀ y ∈ U, g (y, s) = 0

/-- **An extension from the faces**: smooth functions over the faces which agree where these meet
extend near each point, by the alternating sum of their pullbacks along the retractions. -/
theorem exists_isFaceExtension {b : Fin (l + 2) → X × ExtSimplex l → F}
    (hb : ∀ j, IsSmoothOver (b j))
    (hbb : ∀ (j k : Fin (l + 2)) (s : ExtSimplex (l + 1)), s.1 j = 0 → s.1 k = 0 →
      ∀ y, b j (y, ExtSimplex.faceProj j s) = b k (y, ExtSimplex.faceProj k s))
    (s₀ : ExtSimplex (l + 1)) :
    ∃ g, IsSmoothOver g ∧ IsFaceExtension b s₀ g := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, s₀.1 k ≠ 0 := by
    by_contra h
    exact one_ne_zero (s₀.2.symm.trans (Finset.sum_eq_zero fun i _ ↦
      not_not.1 fun hi ↦ h ⟨i, hi⟩))
  let J₀ : Finset (Fin (l + 2)) := Finset.univ.filter fun j ↦ s₀.1 j = 0
  have hmem : ∀ {J : Finset (Fin (l + 2))}, J ⊆ J₀ → ∀ {j}, j ∈ J → s₀.1 j = 0 :=
    fun hJ j hj ↦ (Finset.mem_filter.1 (hJ hj)).2
  have hkJ : ∀ J ⊆ J₀, k ∉ J := fun J hJ h ↦ hk (hmem hJ h)
  -- the function of one part
  let c : Finset (Fin (l + 2)) → X × ExtSimplex (l + 1) → F := fun J q ↦
    if hJ : J.Nonempty then b hJ.choose (q.1, ExtSimplex.faceProj hJ.choose
      (faceProjection J k q.2)) else 0
  have hc : ∀ J, IsSmoothOver (c J) := fun J ↦ by
    by_cases hJ : J.Nonempty
    · simp only [IsSmoothOver, c, dif_pos hJ]
      exact (hb _).contDiff_comp contDiff_fst
        (((ExtSimplex.pushforward _).contDiff.comp contDiff_faceProjection).comp contDiff_snd)
    · simp only [IsSmoothOver, c, dif_neg hJ]
      exact contDiff_const
  refine ⟨fun q ↦ ∑ J ∈ J₀.powerset.erase ∅, ((-1 : ℝ) ^ (J.card + 1)) • c J q,
    ContDiff.sum fun J _ ↦ (hc J).const_smul _, ⟨?_, fun U hU ↦ ?_⟩⟩
  · have hO : ∀ᶠ s : ExtSimplex (l + 1) in 𝓝 s₀, ∀ i, s₀.1 i ≠ 0 → s.1 i ≠ 0 :=
      eventually_all.2 fun i ↦ by
        by_cases hi : s₀.1 i = 0
        · exact .of_forall fun _ h ↦ absurd hi h
        · exact (((continuous_apply i).comp continuous_subtype_val).continuousAt.eventually_ne
            hi).mono fun _ h _ ↦ h
    filter_upwards [hO] with s hs j hj y
    have hjJ₀ : j ∈ J₀ :=
      Finset.mem_filter.2 ⟨Finset.mem_univ j, not_not.1 fun h ↦ hs j h hj⟩
    have hfix : faceProjection ({j} : Finset (Fin (l + 2))) k s = s := by
      rw [← insert_empty_eq, faceProjection_insert (by
        simpa using fun (h : k = j) ↦ hkJ J₀ subset_rfl (h ▸ hjJ₀)) hj]
      exact ExtSimplex.ext (funext fun i ↦ by simp [faceProjection])
    rw [sum_erase_empty_neg_one_pow_smul hjJ₀ (fun J ↦ c J (y, s)) fun J hJ hne ↦ ?_]
    · simp only [c, dif_pos (Finset.singleton_nonempty j)]
      rw [Finset.mem_singleton.1 (Finset.singleton_nonempty j).choose_spec, hfix]
    · have hkins : k ∉ insert j J := by
        rw [Finset.mem_insert, not_or]
        exact ⟨fun h ↦ hkJ J₀ subset_rfl (h ▸ hjJ₀),
          hkJ J (hJ.trans (Finset.erase_subset _ _))⟩
      simp only [c, dif_pos hne, dif_pos (Finset.insert_nonempty j J)]
      have hproj := faceProjection_insert hkins hj
      rw [hproj]
      exact hbb _ _ _ (hproj ▸ faceProjection_apply_mem hkins s
          (Finset.insert_nonempty j J).choose_spec)
        (faceProjection_apply_mem (fun h ↦ hkins (Finset.mem_insert_of_mem h)) s hne.choose_spec) y
  · have hJ : ∀ J ∈ J₀.powerset.erase ∅, ∀ᶠ s in 𝓝 s₀, ∀ y ∈ U, c J (y, s) = 0 := fun J hJ ↦ by
      obtain ⟨hne, hJ⟩ := Finset.mem_erase.1 hJ
      have hne : J.Nonempty := Finset.nonempty_iff_ne_empty.2 hne
      have hJ₀ := Finset.mem_powerset.1 hJ
      have hcont : Continuous (faceProjection J k : ExtSimplex (l + 1) → ExtSimplex (l + 1)) :=
        continuous_induced_rng.2 (by
          simpa [Function.comp_def] using
            contDiff_faceProjection.continuous.comp (ExtSimplex.chart (l + 1)).continuous)
      have hfix : faceProjection J k s₀ = s₀ := ExtSimplex.ext (funext fun i ↦ by
        have hsum : ∑ j ∈ J, s₀.1 j = 0 := Finset.sum_eq_zero fun j hj ↦ hmem hJ₀ hj
        by_cases hi : i ∈ J
        · simp [faceProjection, hi, hsum, hmem hJ₀ hi]
        · simp [faceProjection, hi, hsum])
      have ht : Tendsto (fun s ↦ ExtSimplex.faceProj hne.choose (faceProjection J k s)) (𝓝 s₀)
          (𝓝 (ExtSimplex.faceProj hne.choose s₀)) := by
        have h := ((ExtSimplex.continuous_faceProj hne.choose).comp hcont).tendsto s₀
        rwa [Function.comp_apply, hfix] at h
      filter_upwards [ht.eventually (hU _ (hmem hJ₀ hne.choose_spec))] with s hs y hy
      simp only [c, dif_pos hne]
      exact hs y hy
    filter_upwards [(eventually_all_finset _).2 hJ] with s hs y hy
    exact Finset.sum_eq_zero fun J hJ ↦ by rw [hs J hJ y hy, smul_zero]

/-- Conditions on functions at the points of the extended simplices of the simplices of a
simplicial set under which smooth families of allowed functions extend from boundaries. -/
structure AllowedFunctions (K : SSet.{0}) (X F : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- The function is allowed at the point of the simplex. -/
  Allows : ∀ ⦃L : SimplexCategoryᵒᵖ⦄,
    K.obj L → ExtSimplex L.unop.len → (X × ExtSimplex L.unop.len → F) → Prop
  /-- Allowed functions pull back along the simplicial operators. -/
  map_allows : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L)
    (s : ExtSimplex L'.unop.len) (u : X × ExtSimplex L.unop.len → F), IsSmoothOver u →
      Allows x (ExtSimplex.map f.unop.toOrderHom s) u →
        Allows (K.map f x) s fun q ↦ u (q.1, ExtSimplex.map f.unop.toOrderHom q.2)
  /-- The condition only sees the function near the slice over the point. -/
  congr : ∀ ⦃L⦄ (x : K.obj L) (s : ExtSimplex L.unop.len)
    (u u' : X × ExtSimplex L.unop.len → F),
      (∀ᶠ t in 𝓝 s, ∀ y, u (y, t) = u' (y, t)) → Allows x s u → Allows x s u'
  /-- Combinations with coefficients depending on the point are allowed. -/
  combination : ∀ ⦃L⦄ (x : K.obj L) (s : ExtSimplex L.unop.len) (c : ExtSimplex L.unop.len → ℝ)
    (u u' : X × ExtSimplex L.unop.len → F), (∀ t, ContDiff ℝ ∞ fun y ↦ u (y, t)) →
      (∀ t, ContDiff ℝ ∞ fun y ↦ u' (y, t)) → 0 ≤ c s → c s ≤ 1 → Allows x s u → Allows x s u' →
        Allows x s fun q ↦ c q.2 • u q + (1 - c q.2) • u' q
  /-- An allowed smooth function is allowed nearby. -/
  eventually : ∀ ⦃L⦄ (x : K.obj L) (s : ExtSimplex L.unop.len)
    (u : X × ExtSimplex L.unop.len → F), IsSmoothOver u → Allows x s u →
      ∀ᶠ t in 𝓝 s, Allows x t u
  /-- Some smooth function is allowed at each point. -/
  exists_allows : ∀ ⦃L⦄ (x : K.obj L) (s : ExtSimplex L.unop.len),
    ∃ u, IsSmoothOver u ∧ Allows x s u
  /-- Extensions from faces with allowed functions are allowed. -/
  allows_extension : ∀ ⦃l : ℕ⦄ (x : K.obj (op ⦋l + 1⦌))
    (b : Fin (l + 2) → X × ExtSimplex l → F) (s : ExtSimplex (l + 1))
    (g : X × ExtSimplex (l + 1) → F), (∀ j, IsSmoothOver (b j)) → IsSmoothOver g →
      IsFaceExtension b s g → (∃ j, s.1 j = 0) →
      (∀ j, s.1 j = 0 →
        Allows (K.map (SimplexCategory.δ j).op x) (ExtSimplex.faceProj j s) (b j)) →
        Allows x s g

namespace AllowedFunctions

variable {K : SSet.{0}} (R : AllowedFunctions K X F)

/-- The simplices with a smooth family of allowed functions. -/
def decorated : SSet.{0} where
  obj L := {z : K.obj L × (X × ExtSimplex L.unop.len → F) //
    IsSmoothOver z.2 ∧ ∀ s, R.Allows z.1 s z.2}
  map f := ↾fun z ↦ ⟨(K.map f z.1.1,
      fun q ↦ z.1.2 (q.1, ExtSimplex.map f.unop.toOrderHom q.2)),
    z.2.1.comp_map _, fun s ↦ R.map_allows f _ s _ z.2.1 (z.2.2 _)⟩
  map_id L := ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext <| Prod.ext (by simp)
    (funext fun q ↦ congrArg z.1.2 (congrArg (Prod.mk q.1) (ExtSimplex.map_id q.2)))
  map_comp f g := ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext <| Prod.ext (by simp)
    (funext fun q ↦ congrArg z.1.2
      (congrArg (Prod.mk q.1) (ExtSimplex.map_comp g.unop.toOrderHom f.unop.toOrderHom q.2)))

/-- The functions are forgotten. -/
def proj : R.decorated ⟶ K where
  app _ := ↾fun z ↦ z.1.1
  naturality _ _ _ := rfl

/-- A positive combination of allowed functions is a multiple of an allowed one. -/
theorem exists_sum_eq_smul {L : SimplexCategoryᵒᵖ} (x : K.obj L) (s : ExtSimplex L.unop.len)
    {ι : Type*} {I : Finset ι} (hI : I.Nonempty) (c : ι → ExtSimplex L.unop.len → ℝ)
    (hc : ∀ i t, 0 ≤ c i t) (u : ι → X × ExtSimplex L.unop.len → F)
    (hu : ∀ i t, ContDiff ℝ ∞ fun y ↦ u i (y, t)) (hR : ∀ i ∈ I, R.Allows x s (u i)) :
    ∃ v : X × ExtSimplex L.unop.len → F, (∀ t, ContDiff ℝ ∞ fun y ↦ v (y, t)) ∧
      R.Allows x s v ∧ ∀ y t, ∑ i ∈ I, c i t • u i (y, t) = (∑ i ∈ I, c i t) • v (y, t) := by
  classical
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact ⟨u a, hu a, hR a (Finset.mem_singleton_self a), fun y t ↦ by simp⟩
  | cons a I ha hI ih =>
    obtain ⟨v, hv, hvR, hsum⟩ := ih fun i hi ↦ hR i (Finset.mem_cons.2 (Or.inr hi))
    let C : ExtSimplex L.unop.len → ℝ := fun t ↦ ∑ i ∈ I, c i t
    let r : ExtSimplex L.unop.len → ℝ := fun t ↦ c a t / (c a t + C t)
    have hC : ∀ t, 0 ≤ C t := fun t ↦ Finset.sum_nonneg fun i _ ↦ hc i t
    refine ⟨fun q ↦ r q.2 • u a q + (1 - r q.2) • v q,
      fun t ↦ ((hu a t).const_smul (r t)).add ((hv t).const_smul (1 - r t)),
      R.combination x s r _ _ (hu a) hv (div_nonneg (hc a s) (add_nonneg (hc a s) (hC s)))
        (div_le_one_of_le₀ (le_add_of_nonneg_right (hC s)) (add_nonneg (hc a s) (hC s)))
        (hR a (Finset.mem_cons_self a I)) hvR, fun y t ↦ ?_⟩
    have hr : (c a t + C t) * r t = c a t := by
      rcases eq_or_ne (c a t + C t) 0 with h | h
      · rw [h, zero_mul]
        linarith [hc a t, hC t]
      · exact mul_div_cancel₀ _ h
    rw [Finset.sum_cons, Finset.sum_cons, hsum, smul_add, smul_smul, smul_smul, hr, mul_sub,
      mul_one, hr, add_sub_cancel_left]

/-- **Smooth families of allowed functions on the faces extend**, and there are some over a
point. -/
theorem exists_family_extension {n : ℕ} (x : K.obj (op ⦋n + 1⦌))
    (b : Fin (n + 2) → X × ExtSimplex n → F) (hb : ∀ j, IsSmoothOver (b j))
    (hbb : ∀ (j k : Fin (n + 2)) (s : ExtSimplex (n + 1)), s.1 j = 0 → s.1 k = 0 →
      ∀ y, b j (y, ExtSimplex.faceProj j s) = b k (y, ExtSimplex.faceProj k s))
    (hbR : ∀ j z, R.Allows (K.map (SimplexCategory.δ j).op x) z (b j)) :
    ∃ u, IsSmoothOver u ∧ (∀ s, R.Allows x s u) ∧
      ∀ j q, u (q.1, ExtSimplex.map j.succAbove q.2) = b j q := by
  classical
  let e := ExtSimplex.chart (n + 1)
  -- allowed local choices which agree with the functions given on the faces
  have hloc : ∀ v : Fin (n + 1) → ℝ, ∃ (O : Set (Fin (n + 1) → ℝ))
      (g : X × ExtSimplex (n + 1) → F), IsOpen O ∧ v ∈ O ∧ IsSmoothOver g ∧
        ∀ w ∈ O, R.Allows x (e.symm w) g ∧
          ∀ j, (e.symm w).1 j = 0 → ∀ y, g (y, e.symm w) =
            b j (y, ExtSimplex.faceProj j (e.symm w)) := fun v ↦ by
    obtain ⟨g, hg, hgR, hgb⟩ : ∃ g, IsSmoothOver g ∧ R.Allows x (e.symm v) g ∧
        ∀ᶠ s in 𝓝 (e.symm v), ∀ j, s.1 j = 0 → ∀ y,
          g (y, s) = b j (y, ExtSimplex.faceProj j s) := by
      by_cases h : ∃ j, (e.symm v).1 j = 0
      · obtain ⟨g, hg, hgb⟩ := exists_isFaceExtension hb hbb (e.symm v)
        exact ⟨g, hg, R.allows_extension x b _ g hb hg hgb h fun j _ ↦ hbR j _, hgb.eq_face⟩
      · obtain ⟨g, hg, hgR⟩ := R.exists_allows x (e.symm v)
        refine ⟨g, hg, hgR, (eventually_all.2 fun i ↦ ?_).mono
          fun t (ht : ∀ i, t.1 i ≠ 0) j hj ↦ absurd hj (ht j)⟩
        exact ((continuous_apply i).comp continuous_subtype_val).continuousAt.eventually_ne
          fun hi ↦ h ⟨i, hi⟩
    obtain ⟨O, hO, hOo, hvO⟩ := eventually_nhds_iff.1
      ((e.symm.continuous.tendsto v).eventually ((R.eventually x _ g hg hgR).and hgb))
    exact ⟨O, g, hOo, hvO, hg, hO⟩
  choose O g hOo hvO hg hgO using hloc
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Fin (n + 1) → ℝ)
    isClosed_univ O hOo fun v _ ↦ mem_iUnion.2 ⟨v, hvO v⟩
  let u : X × ExtSimplex (n + 1) → F := fun q ↦ ∑ᶠ i, ρ i (e q.2) • g i q
  -- near each parameter a finite combination
  have hsum : ∀ s₀, ∀ᶠ s in 𝓝 s₀, ∑ i ∈ ρ.fintsupport (e s₀), ρ i (e s) = 1 ∧
      ∀ y, u (y, s) = ∑ i ∈ ρ.fintsupport (e s₀), ρ i (e s) • g i (y, s) := fun s₀ ↦ by
    filter_upwards [(e.continuous.tendsto s₀).eventually
      (ρ.eventually_finsupport_subset (e s₀))] with s hs
    refine ⟨ρ.sum_finsupport' (e s) (mem_univ _) hs, fun y ↦ ?_⟩
    refine finsum_eq_sum_of_support_subset _ fun i hi ↦ hs ?_
    rw [ρ.mem_finsupport]
    exact fun h ↦ hi (by simp [h])
  refine ⟨u, ?_, fun s ↦ ?_, fun j q ↦ ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun q₀ ↦ ?_
    refine ContDiffAt.congr_of_eventuallyEq
      (f := fun q ↦ ∑ i ∈ ρ.fintsupport (e (e.symm q₀.2)),
        ρ i q.2 • g i (q.1, e.symm q.2)) ?_ ?_
    · exact (ContDiff.sum fun i _ ↦ (((contMDiff_iff_contDiff.1 (ρ i).contMDiff).comp
        contDiff_snd).smul (hg i))).contDiffAt
    · filter_upwards [((e.symm.continuous.comp continuous_snd).tendsto q₀).eventually
        (hsum (e.symm q₀.2))] with q hq
      simpa using hq.2 q.1
  · have hne : (ρ.fintsupport (e s)).Nonempty := by
      by_contra h
      have := ((hsum s).self_of_nhds).1
      rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty] at this
      exact zero_ne_one this
    obtain ⟨v, -, hvR, hv⟩ := R.exists_sum_eq_smul x s hne (fun i t ↦ ρ i (e t))
      (fun i t ↦ ρ.nonneg i _) g (fun i t ↦ (hg i).contDiff_slice t) fun i hi ↦ by
        simpa using (hgO i (e s) (hρ i ((ρ.mem_fintsupport_iff _ i).1 hi))).1
    refine R.congr x s v u ((hsum s).mono fun t ht y ↦ ?_) hvR
    rw [ht.2, hv, ht.1, one_smul]
  · obtain ⟨y, z⟩ := q
    set s := ExtSimplex.map j.succAbove z with hs
    obtain ⟨h1, h2⟩ := (hsum s).self_of_nhds
    show u (y, s) = b j (y, z)
    rw [h2, Finset.sum_congr rfl (g := fun i ↦ ρ i (e s) • b j (y, z)) fun i hi ↦ ?_,
      ← Finset.sum_smul, h1, one_smul]
    have hz : (e.symm (e s)).1 j = 0 := by
      simpa [hs] using ExtSimplex.map_succAbove_val_self j z
    have := (hgO i (e s) (hρ i ((ρ.mem_fintsupport_iff _ i).1 hi))).2 j hz y
    simp only [Homeomorph.symm_apply_apply] at this
    rw [this, hs, ExtSimplex.faceProj_map]

/-- The families extend over every simplex from its boundary. -/
theorem rlp_proj : (MorphismProperty.monomorphisms SSet.{0}).rlp R.proj := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨l⟩
  refine ⟨fun {σ τ} sq ↦ ?_⟩
  obtain _ | n := l
  · let x : K.obj (op ⦋0⦌) := SSet.yonedaEquiv τ
    obtain ⟨u, hu, huR⟩ := R.exists_allows x (ExtSimplex.vertex 0)
    refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm
      (show R.decorated _⦋0⦌ from ⟨(x, u), hu, fun s ↦ by
        rwa [DimensionZero.subsingleton_extSimplex_zero s (ExtSimplex.vertex 0)]⟩),
      SSet.boundary.hom_ext₀, ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  let x : K.obj (op ⦋n + 1⦌) := SSet.yonedaEquiv τ
  let b : Fin (n + 2) → R.decorated _⦋n⦌ := fun j ↦ SSet.yonedaEquiv (SSet.boundary.ι j ≫ σ)
  have hbx : ∀ j, (b j).1.1 = K.map (SimplexCategory.δ j).op x := fun j ↦ by
    have h : SSet.stdSimplex.δ j ≫ τ = SSet.boundary.ι j ≫ σ ≫ R.proj := by
      rw [sq.w, ← Category.assoc, SSet.boundary.ι_ι]
    have h2 := congrArg SSet.yonedaEquiv h
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp] at h2
    exact h2.symm
  have hlt : ∀ (j k : Fin (n + 2)) (s : ExtSimplex (n + 1)), j < k → s.1 j = 0 → s.1 k = 0 →
      ∀ y, (b j).1.2 (y, ExtSimplex.faceProj j s) = (b k).1.2 (y, ExtSimplex.faceProj k s) :=
    fun j k s hjk hj hk y ↦ by
      obtain ⟨m, f, g, w, hδ, -, hwf, hwg⟩ := DimensionZero.exists_common_face j k s hjk hj hk
      obtain ⟨f', g', rfl, rfl, hc⟩ := hδ σ
      rw [hwf, hwg]
      exact congrFun (congrArg (fun z ↦ z.1.2) hc) (y, w)
  obtain ⟨u, hu, huR, hub⟩ := R.exists_family_extension x (fun j ↦ (b j).1.2)
    (fun j ↦ (b j).2.1) (fun j k s hj hk y ↦ by
      rcases lt_trichotomy j k with h | rfl | h
      · exact hlt j k s h hj hk y
      · rfl
      · exact (hlt k j s h hk hj y).symm)
    fun j z ↦ hbx j ▸ (b j).2.2 z
  refine CommSq.HasLift.mk'
    { l := SSet.yonedaEquiv.symm (show R.decorated _⦋n + 1⦌ from ⟨(x, u), hu, huR⟩)
      fac_left := SSet.boundary.hom_ext fun j ↦ ?_
      fac_right := ?_ }
  · apply SSet.yonedaEquiv.injective
    rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply]
    exact Subtype.ext (Prod.ext (hbx j).symm (funext fun q ↦ hub j q))
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl

/-- **Choosing smooth families of allowed functions is a weak equivalence.** -/
theorem isWeakEquivalence_proj : Canon.IsWeakEquivalence R.proj :=
  Canon.IsWeakEquivalence.of_rlp R.rlp_proj

end AllowedFunctions

end TangleGeneral.Higher
