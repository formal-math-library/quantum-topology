import Canon.Other.Proofs.Lemmas.Knot.GaussPhase.Winding
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.Directions

/-!
# Linking with two links that differ in a small set

Two links with the same framed points outside a closed set, with agreeing directions there, are
carried by a map of framed points that sends the inside of the second to one point. Then their
linking numbers with a loop differ by that of any loop that runs through what remains of the
first inside.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon.Skein.WritheForm

open FrameParity

variable {L N : FramedLink (𝓡 3) E3} {σ : Fin L.numComponents → ℤˣ}
  {σ' : Fin N.numComponents → ℤˣ} {C : Set E3}

/-- Outside the set where two links differ their components are locally the same up to a change
of parameter, increasing for agreeing directions. -/
lemma exists_reparam_outside (hC : IsClosed C)
    (hout : ∀ z : TangentBundle (𝓡 3) E3, z.proj ∉ C → (z ∈ L.support ↔ z ∈ N.support))
    (hdir : ∀ p ∈ N.image, p ∉ C → 0 < ⟪velocityField L σ p, velocityField N σ' p⟫)
    {i : Fin L.numComponents} {t : ℝ} (ht : L.curve i t ∉ C) :
    ∃ (j : Fin N.numComponents) (u : ℝ → ℝ), N.curve j (u t) = L.curve i t ∧
      DifferentiableAt ℝ u t ∧ (∀ᶠ x in 𝓝 t, L.band i x = N.band j (u x)) ∧
      0 < ((σ i : ℤ) : ℝ) * ((σ' j : ℤ) : ℝ) * deriv u t := by
  have hev : ∀ᶠ x in 𝓝 t, L.band i x ∈ N.support :=
    ((L.continuous_curve i).continuousAt.eventually_mem (hC.isOpen_compl.mem_nhds ht)).mono
      fun x hx => (hout _ hx).1 (mem_iUnion.2 ⟨i, x, rfl⟩)
  have hev' : ∀ᶠ x in 𝓝 t, L.curve i x ∈ N.image :=
    hev.mono fun x hx => ⟨_, hx, rfl⟩
  obtain ⟨j, s, hs⟩ := exists_curve_eq hev'.self_of_nhds
  obtain ⟨u, hus, hu, -, he, hd⟩ := exists_reparam_through (contDiff_curve L i).contDiffAt
    (tangent_ne_zero i t) hev' hs
  refine ⟨j, u, by rw [hus, hs], hu.differentiableAt (by simp),
    (he.and hev).mono fun x hx => N.eq_band_of_mem_support hx.2 hx.1.symm, ?_⟩
  have h := hdir _ hev'.self_of_nhds ht
  nth_rw 2 [← hs] at h
  rw [velocityField_curve, velocityField_curve] at h
  change 0 < ⟪_ • deriv (L.curve i) t, _⟫ at h
  rw [hd, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at h
  nlinarith [sq_nonneg ‖tangent N j s‖]

/-- The linking numbers with `δ` of the images of two links under `P` differ by that of the
loop `D`. -/
theorem sum_linkingNumber_eq_add_loop {δ : ℝ → E3} (hC : IsClosed C)
    (hout : ∀ z : TangentBundle (𝓡 3) E3, z.proj ∉ C → (z ∈ L.support ↔ z ∈ N.support))
    (hdir : ∀ p ∈ N.image, p ∉ C → 0 < ⟪velocityField L σ p, velocityField N σ' p⟫)
    {P : TangentBundle (𝓡 3) E3 → E3} {c : E3}
    (hα : ∀ i, AreDisjointLoops δ fun t => P (L.band i t))
    (hβ : ∀ j, AreDisjointLoops δ fun t => P (N.band j t))
    {D : ℝ → TangentBundle (𝓡 3) E3} (hDp : Function.Periodic D 1)
    (hDC : ∀ s, (D s).proj ∈ C) (hD : AreDisjointLoops δ fun s => P (D s)) (e : ℤˣ)
    (hNc : ∀ j s, N.curve j s ∈ C → P (N.band j s) = c)
    (hLD : ∀ i t, L.curve i t ∈ C → P (L.band i t) ≠ c →
      ∃ u : ℝ → ℝ, D (u t) = L.band i t ∧ DifferentiableAt ℝ u t ∧
        (∀ᶠ x in 𝓝 t, P (L.band i x) = P (D (u x))) ∧
        0 < ((σ i : ℤ) : ℝ) * ((e : ℤ) : ℝ) * deriv u t)
    (hDL : ∀ s, P (D s) ≠ c → ∃ i t, L.band i t = D s)
    (hDN : ∀ s, P (D s) ≠ c → (D s).proj ∉ N.image)
    (hDinj : ∀ s s', P (D s) ≠ c → (D s).proj = (D s').proj → ∃ n : ℤ, s' = s + n) :
    ∑ i, (σ i : ℤ) * linkingNumber (hα i) =
      (∑ j, (σ' j : ℤ) * linkingNumber (hβ j)) + (e : ℤ) * linkingNumber hD := by
  set c₀ := gaussCircle δ c
  have hS : ∀ z, gaussCircle δ (P z) ∈ ({c₀}ᶜ : Set Circle) → P z ≠ c := fun z hz he =>
    hz (by simp [he, c₀])
  have hne : ({c₀}ᶜ : Set Circle).Nonempty :=
    ⟨c₀ * Circle.exp Real.pi, fun h => by
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (mul_eq_left.1 (mem_singleton_iff.1 h))
      have h2 : ((1 : ℤ) : ℝ) = ((2 * n : ℤ) : ℝ) := by push_cast; nlinarith [Real.pi_pos]
      have := Int.cast_injective h2
      omega⟩
  let β : Fin N.numComponents ⊕ Unit → ℝ → E3 :=
    Sum.elim (fun j t => P (N.band j t)) fun _ s => P (D s)
  have hβ' : ∀ k, AreDisjointLoops δ (β k) := by rintro (j | _); exacts [hβ j, hD]
  have key := sum_linkingNumber_eq_of_match (β := β) hα hβ' (σ := σ)
    (σ' := Sum.elim σ' fun _ => e) (key := fun i t => L.curve i t)
    (key' := Sum.elim (fun j t => N.curve j t) fun _ s => (D s).proj)
    (fun i => L.periodic_curve i)
    (by rintro (j | _); exacts [N.periodic_curve j, hDp.comp _])
    (S := {c₀}ᶜ) isOpen_compl_singleton hne
    (fun i i' s t _ h => L.isFramedLinkBand.injective i i' s t h) ?_ ?_ ?_
  · simpa [Fintype.sum_sum_type, β] using key
  · rintro (j | u) (j' | u') s t hs h <;> simp only [Sum.elim_inl, Sum.elim_inr, β] at hs h
    · exact ⟨congrArg _ (N.isFramedLinkBand.injective j j' s t h).1,
        (N.isFramedLinkBand.injective j j' s t h).2⟩
    · exact absurd (hNc j s (h ▸ hDC t)) (hS _ hs)
    · exact absurd (h ▸ FramedLink.mem_image.2 ⟨j', t, rfl⟩) (hDN s (hS _ hs))
    · exact ⟨rfl, hDinj s t (hS _ hs) h⟩
  · intro i t ht
    by_cases hC' : L.curve i t ∈ C
    · obtain ⟨u, hu, hud, hev, hsgn⟩ := hLD i t hC' (hS _ ht)
      exact ⟨.inr (), u, congrArg (·.proj) hu, hud, hev, hsgn⟩
    · obtain ⟨j, u, hu, hud, hev, hsgn⟩ := exists_reparam_outside hC hout hdir hC'
      exact ⟨.inl j, u, hu, hud, hev.mono fun x hx => congrArg P hx, hsgn⟩
  · rintro (j | u) s hs <;> simp only [Sum.elim_inl, Sum.elim_inr, β] at hs ⊢
    · have hC' : N.curve j s ∉ C := fun h => hS _ hs (hNc j s h)
      have hz := (hout (N.band j s) hC').2 (mem_iUnion.2 ⟨j, s, rfl⟩)
      obtain ⟨i, t, ht⟩ := mem_iUnion.1 hz
      exact ⟨i, t, congrArg (·.proj) ht, congrArg P ht⟩
    · obtain ⟨i, t, ht⟩ := hDL s (hS _ hs)
      exact ⟨i, t, congrArg (·.proj) ht, congrArg P ht⟩

end Canon.Skein.WritheForm

end
