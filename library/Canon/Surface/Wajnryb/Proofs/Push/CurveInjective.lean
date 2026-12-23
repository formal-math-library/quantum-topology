/-
The step of the induction on the genus: the group of the first curve is mapped injectively.
-/
import Canon.Surface.Wajnryb.Proofs.Push.Complete
import Canon.Surface.Wajnryb.Proofs.Push.Flip
import Canon.Surface.Wajnryb.Proofs.Push.Transfer
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The group of the first curve

A word `u` fixing the first curve and acting trivially keeps its direction, so by completeness in
genus `g - 1` it is a product of pushes, turned pushes and a power of the first twist. The first
factor is trivial on the closed cut surface, so it lies in the normal closure of the relator of
that surface, which the turn fixes. What is left is a turned push and a power of the first twist,
and these act freely.

## Main results

* `Surface.Wajnryb.Relations.mem_pushKernel_of_cut`: the effect of completeness.
* `Surface.Wajnryb.Relations.eq_one_of_separation`: the step.
-/

namespace Surface.Wajnryb

variable {G : Type} [Group G] {g : ℕ} {x : ℕ → G}

/-- The cut family in a quotient has the relations of genus `g - 1`. -/
theorem Relations.hasRelations_cutMember (R : Relations g x)
    (hh : g = 3 → hyperWord g x ^ 2 = 1) {Q : Type*} [Group Q] (π : curveGroup g x →* Q)
    (C : CutData g x (curveGroup g x) π (cutMember g x)) :
    HasRelations (g - 1) fun i => π (cutMember g x i) := by
  rcases eq_or_ne g 3 with hg | hg
  · have B := C.isBraidFive_two R hg
    obtain ⟨h6, h2, hc⟩ := C.relations_two R hg (hh hg)
    rw [HasRelations, if_pos (by omega)]
    exact ⟨B, by simpa using h6, by simpa using h2, by simpa using hc⟩
  · have := R.three_le
    rw [hasRelations_iff (by omega)]
    exact C.relations R (by omega)

namespace Relations

variable (R : Relations g x)
  (hP : ∀ u ∈ keepGroup g x, ∀ n ∈ pushGroup g x,
    u * n * u⁻¹ ∈ pushGroup g x ⊔ Subgroup.zpowers (x 1))
  (hD : (x 1 * x 2) ^ 6 ∈ pushGroup g x ⊔ Subgroup.zpowers (x 1))
include R hP hD

/-- If a complete family is the image of the cut family under a homomorphism `θ` killing the
first twist, the turn and the first push, then a word keeping the curve that `θ` kills lies in
the kernel of the pushes, provided the turn does not keep the curve. -/
theorem mem_pushKernel_of_cut (hh : g = 3 → hyperWord g x ^ 2 = 1)
    (hf : flipWord x ∉ keepGroup g x) {T : Type*} [Group T] (θ : curveGroup g x →* T)
    {a : ℕ → T} (hlow : IsComplete (g - 1) a)
    (ha : ∀ i ≤ 2 * (g - 1), θ (cutMember g x i) = a i)
    (kills : ∀ v : curveGroup g x,
      (v : G) = x 1 ∨ (v : G) = flipWord x ∨ (v : G) = x 3 * (x 0)⁻¹ → θ v = 1)
    {u : curveGroup g x} (hu : (u : G) ∈ keepGroup g x) (hθ : θ u = 1) :
    (u : G) ∈ pushKernel g x := by
  have := R.three_le
  have hD' := pushGroup_sup_le_keepGroup hD
  set f := flipWord x with hfdef
  have hs : f * f ∈ pushKernel g x :=
    R.flipWord_sq_mem (pushGroup_sup_le_pushKernel hD) one_mem_pushKernel
  set gens : Set (curveGroup g x) :=
    {v | (v : G) = x 1 ∨ (v : G) = flipWord x ∨ (v : G) = x 3 * (x 0)⁻¹}
  set K := Subgroup.normalClosure gens
  let π := QuotientGroup.mk' K
  have hπ : ∀ v ∈ gens, π v = 1 := fun v hv =>
    (QuotientGroup.eq_one_iff v).2 (Subgroup.subset_normalClosure hv)
  have C : CutData g x (curveGroup g x) π (cutMember g x) :=
    cutData_curveGroup R π (hπ _ (.inl rfl)) (hπ _ (.inr (.inl rfl))) (hπ _ (.inr (.inr rfl)))
  have hK : K ≤ θ.ker := Subgroup.normalClosure_le_normal fun v hv => kills v hv
  obtain ⟨w, hw⟩ : π u ∈
      (FreeGroup.lift fun i : Fin (2 * (g - 1) + 1) => π (cutMember g x i)).range := by
    rw [FreeGroup.range_lift_eq_closure]
    refine Subgroup.closure_mono ?_ (C.map_mem_closure R u u.2)
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩
  have huK : u ∈ K := by
    rw [← QuotientGroup.eq_one_iff]
    show π u = 1
    rw [← hw]
    refine hlow _ (R.hasRelations_cutMember hh π C) w ?_
    let θ' := QuotientGroup.lift K θ hK
    have e : ∀ v, θ' (π v) = θ v := fun v => QuotientGroup.lift_mk' K hK v
    have hcomp : θ'.comp (FreeGroup.lift fun i : Fin (2 * (g - 1) + 1) => π (cutMember g x i)) =
        FreeGroup.lift fun i : Fin (2 * (g - 1) + 1) => a i :=
      FreeGroup.ext_hom _ _ fun i => by
        simp [e, ha i (Nat.lt_succ_iff.1 i.isLt)]
    rw [← hcomp, MonoidHom.comp_apply, hw, e, hθ]
  let E : Subgroup (curveGroup g x) :=
    { carrier := {v | (v : G) ∈ pushKernel g x ∨ (v : G) * f⁻¹ ∈ pushKernel g x}
      one_mem' := .inl (one_mem _)
      mul_mem' := by
        intro a b ha hb
        have turn : ∀ n ∈ pushKernel g x, f * n * f⁻¹ ∈ pushKernel g x := fun n hn =>
          R.conj_mem_pushKernel hP hD flipWord_mem_curveGroup hn
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact .inl (mul_mem ha hb)
        · exact .inr (by simpa [mul_assoc] using mul_mem ha hb)
        · exact .inr (by simpa [mul_assoc] using mul_mem ha (turn _ hb))
        · exact .inl (by simpa [mul_assoc] using mul_mem (mul_mem ha (turn _ hb)) hs)
      inv_mem' := by
        intro a ha
        rcases ha with ha | ha
        · exact .inl (inv_mem ha)
        · refine .inr ?_
          have := mul_mem (R.conj_mem_pushKernel hP hD (inv_mem flipWord_mem_curveGroup)
            (inv_mem ha)) (inv_mem hs)
          simpa [mul_assoc, ← hfdef] using this }
  have hE : E.Normal := ⟨fun v hv c => by
    rcases hv with hv | hv
    · exact .inl (R.conj_mem_pushKernel hP hD c.2 hv)
    · refine .inr ?_
      have := mul_mem (R.conj_mem_pushKernel hP hD c.2 hv) (R.flipWord_central hP hD c.2)
      simpa [mul_assoc, ← hfdef] using this⟩
  have hsub : gens ⊆ E := by
    rintro v (hv | hv | hv)
    · exact .inl (by rw [hv]; exact one_mem_pushKernel)
    · exact .inr (by rw [hv]; simp [hfdef])
    · exact .inl (by
        rw [hv]
        exact (mem_pushKernel
          (Subgroup.subset_closure ⟨0, show 0 < 2 * (g - 1) by omega, rfl⟩)).1)
  rcases Subgroup.normalClosure_le_normal hsub huK with h | h
  · exact h
  · exact absurd (by simpa using mul_mem (inv_mem (R.pushKernel_le_keepGroup h)) hu) hf

/-- **The step.** A word in the group of the first curve that `φ` kills is trivial, given the
separation of that group by `φ`: no word keeping the curve times the turn is killed, `θ` factors
through `φ` and carries the cut family to a complete one, and the pushes along the free basis
`b` act freely with the first twist and, beside turned pushes, as on the surface with relator
`r`. -/
theorem eq_one_of_separation (hh : g = 3 → hyperWord g x ^ 2 = 1)
    {M : Type*} [Group M] (φ : G →* M)
    (sep : ∀ v ∈ keepGroup g x, φ (v * flipWord x) ≠ 1)
    {T : Type*} [Group T] (θ : curveGroup g x →* T)
    (hθ : ∀ v : curveGroup g x, φ v = 1 → θ v = 1)
    {a : ℕ → T} (hlow : IsComplete (g - 1) a)
    (ha : ∀ i ≤ 2 * (g - 1), θ (cutMember g x i) = a i)
    (kills : ∀ v : curveGroup g x,
      (v : G) = x 1 ∨ (v : G) = flipWord x ∨ (v : G) = x 3 * (x 0)⁻¹ → θ v = 1)
    {F : Type*} [Group F] (b : F →* G) (hb : b.range = pushGroup g x) {r : F}
    (hr : Commute (flipWord x) (b r))
    (free : ∀ (v : F) (k : ℤ), φ (b v * x 1 ^ k) = 1 → v = 1 ∧ k = 0)
    (closed : ∀ (v v' : F) (k : ℤ),
      φ (b v * (flipWord x * b v' * (flipWord x)⁻¹) * x 1 ^ k) = 1 →
        v ∈ Subgroup.normalClosure {r})
    {u : G} (hu : u ∈ curveGroup g x) (h1 : φ u = 1) : u = 1 := by
  have hD' := pushGroup_sup_le_keepGroup hD
  set f := flipWord x
  have hf : f ∉ keepGroup g x := fun h => sep _ (inv_mem h) (by simp [f])
  have hk : u ∈ keepGroup g x := by
    refine (R.mem_or_mul_mem_keepGroup hD' hu).resolve_right fun h => sep _ h ?_
    rwa [inv_mul_cancel_right]
  have hN := R.mem_pushKernel_of_cut hP hD hh hf θ hlow ha kills (u := ⟨u, hu⟩) hk (hθ _ h1)
  obtain ⟨n, hn, m, hm, k, rfl⟩ := R.exists_eq_of_mem_pushKernel hP hN
  have hbn : ∀ v, b v ∈ keepGroup g x := fun v =>
    pushGroup_le_keepGroup (hb ▸ ⟨v, rfl⟩ : b v ∈ pushGroup g x)
  obtain ⟨v, rfl⟩ : n ∈ b.range := hb ▸ hn
  set N2 := (pushGroup g x ⊔ Subgroup.zpowers (x 1)).map (MulAut.conj f).toMonoidHom
  have hN2 : (N2.comap b).Normal := ⟨fun c hc e => by
    obtain ⟨p, hp, hpc⟩ := Subgroup.mem_map.1 hc
    refine ⟨f⁻¹ * b e * f * p * (f⁻¹ * b e * f)⁻¹,
      R.conj_mem_sup hP (R.flipWord_conj_mem (hbn e)).2 hp, ?_⟩
    rw [map_mul b, map_mul b, map_inv b, ← hpc]
    show f * (f⁻¹ * b e * f * p * (f⁻¹ * b e * f)⁻¹) * f⁻¹ = b e * (f * p * f⁻¹) * (b e)⁻¹
    group⟩
  have hr2 : r ∈ N2.comap b := ⟨b r, Subgroup.mem_sup_left (hb ▸ ⟨r, rfl⟩), by
    show f * b r * f⁻¹ = b r
    rw [hr.eq, mul_inv_cancel_right]⟩
  obtain ⟨v', hv'⟩ : m ∈ b.range := hb ▸ hm
  obtain ⟨p, hp, hpv⟩ : b v ∈ N2 :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 hr2)
      (closed v v' k (by rw [hv']; exact h1))
  obtain ⟨n', hn', j, rfl⟩ := R.exists_eq_of_mem_sup hp
  obtain ⟨q, hq⟩ : n' * m ∈ b.range := hb ▸ mul_mem hn' hm
  have hzm : Commute (x 1 ^ j) m :=
    (R.commute_one_curveGroup (keepGroup_le_curveGroup (pushGroup_le_keepGroup hm))).zpow_left j
  have hz : Commute (x 1 ^ k) f :=
    (R.flipWord_one.1.symm).zpow_left k
  have e : b v * (f * m * f⁻¹) * x 1 ^ k = f * (b q * x 1 ^ (j + k)) * f⁻¹ := by
    have hz' : Commute (x 1 ^ k) f⁻¹ := hz.inv_right
    rw [← hpv, hq]
    calc f * (n' * x 1 ^ j) * f⁻¹ * (f * m * f⁻¹) * x 1 ^ k
        = f * n' * (x 1 ^ j * m) * (f⁻¹ * x 1 ^ k) := by group
      _ = f * n' * (m * x 1 ^ j) * (x 1 ^ k * f⁻¹) := by rw [hzm.eq, hz'.eq]
      _ = _ := by group
  rw [e] at h1 ⊢
  have h1' : φ (b q * x 1 ^ (j + k)) = 1 := by
    rwa [map_mul, map_mul, map_inv, conj_eq_one_iff] at h1
  obtain ⟨rfl, hjk⟩ := free q (j + k) h1'
  simp [hjk]

end Relations

end Surface.Wajnryb
