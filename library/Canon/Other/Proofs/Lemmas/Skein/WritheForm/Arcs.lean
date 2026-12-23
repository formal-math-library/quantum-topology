import Canon.Other.Proofs.Lemmas.Skein.TraceMap.LocalModels
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.Directions
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.Shift

/-!
# Directions of links with two arcs in a chart

The crossing and its smoothings are each two arcs that outside a slab are the four rays along the
horizontal axes. Signs of the components of two such links agree outside the slab exactly when
the signs of the arcs give the four rays the same signs, and then they determine each other.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon.Skein.WritheForm

open FrameParity

/-- The rays along the horizontal axes, in the order west, south, east, north. -/
def ray : Fin 4 → ℝ → E3
  | 0, t => modelPoint (-t) 0 0
  | 1, t => modelPoint 0 (-t) 0
  | 2, t => modelPoint t 0 0
  | 3, t => modelPoint 0 t 0

lemma ray_notMem_slab (i : Fin 4) {t : ℝ} (ht : 3 / 4 < t) :
    ray i t ∉ slab (3 / 4) (1 / 2) := fun ⟨h0, h1, _⟩ => by
  fin_cases i <;> simp [ray, abs_of_pos (show 0 < t by linarith)] at h0 h1 <;> linarith

/-- Two arcs parametrised by the interval `(-1, 1)` that make up a model and are outside the slab
the rays: the end at the side `s` of the arc `b` is the ray `k b s`. -/
structure IsArcPair (S : Set E3) (c : Bool → ℝ → E3) (k : Bool → ℤˣ → Fin 4) : Prop where
  contDiff : ∀ b, ContDiff ℝ ∞ (c b)
  deriv_ne_zero : ∀ b w, deriv (c b) w ≠ 0
  injOn : ∀ b b', ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ y ∈ Ioo (-1 : ℝ) 1, c b x = c b' y → b = b' ∧ x = y
  eq_union : S ∩ modelBox = c false '' Ioo (-1) 1 ∪ c true '' Ioo (-1) 1
  middle : ∀ b w, |w| ≤ 3 / 4 → c b w ∈ slab (3 / 4) (1 / 2)
  ends : ∀ b (s : ℤˣ), ∀ t ∈ Ioo (3 / 4 : ℝ) 1, c b (((s : ℤ) : ℝ) * t) = ray (k b s) t
  surjective : ∀ i, ∃ b s, k b s = i

/-- Signs of two pairs of arcs give the rays the same signs. -/
abbrev Compatible (k k' : Bool → ℤˣ → Fin 4) (e e' : Bool → ℤˣ) : Prop :=
  ∀ b s b' s', k b s = k' b' s' → s * e b = s' * e' b'

lemma Compatible.symm {k k' : Bool → ℤˣ → Fin 4} {e e' : Bool → ℤˣ}
    (h : Compatible k k' e e') : Compatible k' k e' e := fun b s b' s' he =>
  (h b' s' b s he.symm).symm

variable {S S' : Set E3} {c c' : Bool → ℝ → E3} {k k' : Bool → ℤˣ → Fin 4}

lemma Compatible.left_unique (hc' : IsArcPair S' c' k') {e₁ e₂ f : Bool → ℤˣ}
    (h₁ : Compatible k k' e₁ f) (h₂ : Compatible k k' e₂ f) : e₁ = e₂ := funext fun b => by
  obtain ⟨b', s', h⟩ := hc'.surjective (k b 1)
  simpa using (h₁ b 1 b' s' h.symm).trans (h₂ b 1 b' s' h.symm).symm

lemma IsArcPair.mem (hc : IsArcPair S c k) (b : Bool) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    c b x ∈ S ∩ modelBox := by
  rw [hc.eq_union]
  cases b
  exacts [.inl ⟨x, hx, rfl⟩, .inr ⟨x, hx, rfl⟩]

lemma IsArcPair.exists_arc (hc : IsArcPair S c k) {q : E3} (hq : q ∈ S ∩ modelBox) :
    ∃ b, ∃ x ∈ Ioo (-1 : ℝ) 1, c b x = q := by
  rw [hc.eq_union] at hq
  rcases hq with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  exacts [⟨false, x, hx, rfl⟩, ⟨true, x, hx, rfl⟩]

lemma exists_sign_mul {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (h : 3 / 4 < |x|) :
    ∃ (s : ℤˣ) (t : ℝ), t ∈ Ioo (3 / 4 : ℝ) 1 ∧ x = ((s : ℤ) : ℝ) * t := by
  rcases le_total 0 x with hn | hn
  · exact ⟨1, x, ⟨abs_of_nonneg hn ▸ h, hx.2⟩, by simp⟩
  · exact ⟨-1, -x, ⟨abs_of_nonpos hn ▸ h, by linarith [hx.1]⟩, by simp⟩

lemma mul_mem_Ioo {t : ℝ} (s : ℤˣ) (ht : t ∈ Ioo (3 / 4 : ℝ) 1) :
    ((s : ℤ) : ℝ) * t ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := ht
  rcases Int.units_eq_one_or s with rfl | rfl <;> constructor <;> simp <;> linarith

/-- Models made of such pairs are equal outside the slab. -/
lemma IsArcPair.diff_slab_eq (hc : IsArcPair S c k) (hc' : IsArcPair S' c' k') :
    (S ∩ modelBox) \ slab (3 / 4) (1 / 2) = (S' ∩ modelBox) \ slab (3 / 4) (1 / 2) := by
  have key : ∀ {S S' : Set E3} {c c' : Bool → ℝ → E3} {k k' : Bool → ℤˣ → Fin 4},
      IsArcPair S c k → IsArcPair S' c' k' →
      (S ∩ modelBox) \ slab (3 / 4) (1 / 2) ⊆ (S' ∩ modelBox) \ slab (3 / 4) (1 / 2) := by
    intro S S' c c' k k' hc hc' q ⟨hq, hns⟩
    obtain ⟨b, x, hx, rfl⟩ := hc.exists_arc hq
    obtain ⟨s, t, ht, rfl⟩ := exists_sign_mul hx (not_le.1 fun h => hns (hc.middle b _ h))
    obtain ⟨b', s', h⟩ := hc'.surjective (k b s)
    refine ⟨?_, hns⟩
    rw [hc.ends b s t ht, ← h, ← hc'.ends b' s' t ht]
    exact hc'.mem b' (mul_mem_Ioo s' ht)
  exact (key hc hc').antisymm (key hc' hc)

variable {o : ManifoldOrientation (𝓡 3) E3} {φ : E3 → E3} {K : Set (TangentBundle (𝓡 3) E3)}
  {L N : FramedLink (𝓡 3) E3} {σ : Fin L.numComponents → ℤˣ} {τ : Fin N.numComponents → ℤˣ}

/-- The signs of two links agree outside the slab of a chart. -/
def DirectionsAgree (φ : E3 → E3) (L N : FramedLink (𝓡 3) E3) (σ : Fin L.numComponents → ℤˣ)
    (τ : Fin N.numComponents → ℤˣ) : Prop :=
  ∀ p ∈ N.image, p ∉ φ '' slab (3 / 4) (1 / 2) →
    0 < ⟪velocityField L σ p, velocityField N τ p⟫

open Classical in
/-- The signs of the arcs of a chart against the velocities of a link. -/
def arcSigns (φ : E3 → E3) (c : Bool → ℝ → E3) (L : FramedLink (𝓡 3) E3)
    (σ : Fin L.numComponents → ℤˣ) (b : Bool) : ℤˣ :=
  if 0 < ⟪deriv (fun y => φ (c b y)) 0, velocityField L σ (φ (c b 0))⟫ then 1 else -1

variable (hφ : IsPositiveEmbedding o φ) (hc : IsArcPair S c k) (hL : AgreesWith φ K S L)
include hφ hc

lemma IsArcPair.contDiff_comp (b : Bool) : ContDiff ℝ ∞ fun y => φ (c b y) :=
  (contDiff_of_isPositiveEmbedding hφ).comp (hc.contDiff b)

lemma IsArcPair.deriv_comp_ne_zero (b : Bool) (x : ℝ) : deriv (fun y => φ (c b y)) x ≠ 0 := by
  have h := (((contDiff_of_isPositiveEmbedding hφ).differentiable (by simp) (c b x)).hasFDerivAt
    |>.comp_hasDerivAt x ((hc.contDiff b).differentiable (by simp) x).hasDerivAt).deriv
  show deriv (φ ∘ c b) x ≠ 0
  rw [h]
  exact fun h0 => hc.deriv_ne_zero b x (injective_fderiv hφ _ (h0.trans (map_zero _).symm))

omit hφ in
/-- The velocity along a ray is that of an arc, up to the side. -/
lemma IsArcPair.deriv_ray (b : Bool) (s : ℤˣ) {t : ℝ} (ht : t ∈ Ioo (3 / 4 : ℝ) 1) :
    deriv (fun y => φ (ray (k b s) y)) t =
      ((s : ℤ) : ℝ) • deriv (fun y => φ (c b y)) (((s : ℤ) : ℝ) * t) := by
  rw [← deriv_comp_mul_left (((s : ℤ) : ℝ)) (fun y => φ (c b y)) t]
  exact Filter.EventuallyEq.deriv_eq (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2)
    fun y hy => congrArg φ (hc.ends b s y hy).symm)

include hL

omit hφ in
lemma IsArcPair.mem_image (b : Bool) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : φ (c b x) ∈ L.image :=
  image_of_agreesWith hL ▸ .inr (mem_image_of_mem φ (hc.mem b hx))

omit hφ in
lemma IsArcPair.eventually_mem_image (b : Bool) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    ∀ᶠ y in 𝓝 x, φ (c b y) ∈ L.image :=
  eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun _ hy => hc.mem_image hL b hy

/-- Along the arcs the signs are constant. -/
lemma IsArcPair.arcSigns_pos (b : Bool) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    0 < ((arcSigns φ c L σ b : ℤ) : ℝ) *
      ⟪deriv (fun y => φ (c b y)) x, velocityField L σ (φ (c b x))⟫ := by
  refine inner_velocityField_pos_of_mem isOpen_Ioo isPreconnected_Ioo (hc.contDiff_comp hφ b)
    (fun y _ => hc.deriv_comp_ne_zero hφ b y) (fun y hy => hc.mem_image hL b hy)
    (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 by norm_num) hx ?_
  rw [arcSigns]
  split_ifs with h
  · simpa using h
  · simpa using lt_of_le_of_ne (not_lt.1 h) (inner_velocityField_ne_zero
      (hc.contDiff_comp hφ b).contDiffAt (hc.deriv_comp_ne_zero hφ b 0)
      (hc.eventually_mem_image hL b (by norm_num)))

omit hc hφ hL in
/-- A regular curve in a link is parallel to the field of velocities. -/
lemma exists_deriv_eq_smul_velocityField {γ : ℝ → E3} {t : ℝ} (hγ : ContDiffAt ℝ ∞ γ t)
    (hv : deriv γ t ≠ 0) (h : ∀ᶠ x in 𝓝 t, γ x ∈ L.image) :
    ∃ r : ℝ, deriv γ t = r • velocityField L σ (γ t) := by
  obtain ⟨i, s, hs⟩ : ∃ i s, L.curve i s = γ t := exists_curve_eq h.self_of_nhds
  obtain ⟨u, -, -, -, -, hd⟩ := exists_reparam_through hγ hv h hs
  refine ⟨deriv u t * ((σ i : ℤ) : ℝ), ?_⟩
  rw [hd, ← hs, velocityField_curve, smul_smul, mul_assoc, ← Int.cast_mul, ← Units.val_mul,
    ← sq, Int.units_sq, Units.val_one, Int.cast_one, mul_one]

omit hc hφ hL in
lemma real_sign_mul {s e : ℤˣ} {a : ℝ} (h : 0 < ((e : ℤ) : ℝ) * a) :
    0 < (((s * e : ℤˣ) : ℤ) : ℝ) * (((s : ℤ) : ℝ) * a) := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simpa using h

variable (hc' : IsArcPair S' c' k') (hN : AgreesWith φ K S' N)
include hc' hN

/-- Agreeing signs give the rays the same signs. -/
lemma compatible_of_directionsAgree (h : DirectionsAgree φ L N σ τ) :
    Compatible k k' (arcSigns φ c L σ) (arcSigns φ c' N τ) := by
  intro b s b' s' hk
  have ht : (7 / 8 : ℝ) ∈ Ioo (3 / 4 : ℝ) 1 := by norm_num
  have h1 := real_sign_mul (s := s) (hc.arcSigns_pos (σ := σ) hφ hL b (mul_mem_Ioo s ht))
  have h2 := real_sign_mul (s := s') (hc'.arcSigns_pos (σ := τ) hφ hN b' (mul_mem_Ioo s' ht))
  rw [← real_inner_smul_left, ← hc.deriv_ray b s ht, hc.ends b s _ ht] at h1
  rw [← real_inner_smul_left, ← hc'.deriv_ray b' s' ht, hc'.ends b' s' _ ht, ← hk] at h2
  have hpar : ∃ r : ℝ, deriv (fun y => φ (ray (k b s) y)) (7 / 8) =
      r • velocityField N τ (φ (ray (k b s) (7 / 8))) := by
    obtain ⟨r, hr⟩ := exists_deriv_eq_smul_velocityField (σ := τ)
      (hc'.contDiff_comp hφ b').contDiffAt (hc'.deriv_comp_ne_zero hφ b' _)
      (hc'.eventually_mem_image hN b' (mul_mem_Ioo s' ht))
    refine ⟨((s' : ℤ) : ℝ) * r, ?_⟩
    rw [hk, hc'.deriv_ray b' s' ht, hr, hc'.ends b' s' _ ht, smul_smul]
  obtain ⟨r, hr⟩ := hpar
  have hp := h (φ (ray (k b s) (7 / 8)))
    (by rw [hk, ← hc'.ends b' s' _ ht]; exact hc'.mem_image hN b' (mul_mem_Ioo s' ht))
    fun h' => ray_notMem_slab _ ht.1 (hφ.1.injective.mem_set_image.1 h')
  rw [hr, real_inner_smul_left, real_inner_comm] at h1
  rw [hr, real_inner_smul_left, real_inner_self_eq_norm_sq] at h2
  generalize s * arcSigns φ c L σ b = a at h1 ⊢
  generalize s' * arcSigns φ c' N τ b' = a' at h2 ⊢
  have hA : 0 < ((a : ℤ) : ℝ) * r := by
    rw [← mul_assoc] at h1; exact pos_of_mul_pos_left h1 hp.le
  have hA' : 0 < ((a' : ℤ) : ℝ) * r := by
    rw [← mul_assoc] at h2; exact pos_of_mul_pos_left h2 (sq_nonneg _)
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or a' with rfl | rfl <;>
    first | rfl | (exfalso; simp at hA hA'; linarith)

/-- Signs of a link with compatible signs on arcs of the other determine signs of the other. -/
theorem existsUnique_directionsAgree {f : Bool → ℤˣ}
    (hf : Compatible k k' (arcSigns φ c L σ) f) : ∃! τ, DirectionsAgree φ L N σ τ := by
  have hd := hc.diff_slab_eq hc'
  obtain ⟨τ, ⟨hτ, -⟩, huniq⟩ := existsUnique_signs (L := L) (N := N) (σ := σ)
    (U := φ '' modelBox) (isClosed_image_slab hφ (3 / 4) (1 / 2))
    (image_mono (slab_subset_modelBox (by norm_num) (by norm_num))) isOpen_Ioo
    (c := fun b y => φ (c' b y)) (hc'.contDiff_comp hφ)
    (fun b x _ => hc'.deriv_comp_ne_zero hφ b x)
    (fun b b' x hx y hy e => hc'.injOn b b' x hx y hy (hφ.1.injective e))
    (fun b x hx => hc'.mem_image hN b hx)
    (fun p hp ⟨q, hq, hqp⟩ => by
      obtain ⟨b, x, hx, rfl⟩ :=
        hc'.exists_arc ⟨mem_piece_of_mem hφ hN hq (hqp ▸ hp), hq⟩
      exact ⟨b, x, hx, hqp⟩)
    (fun p ⟨z, hz, hzp⟩ hp' => ⟨z, (mem_support_iff_of_agreesWith hL hN hd (hzp ▸ hp')).2 hz, hzp⟩)
    f (fun b x hx hx' => by
      obtain ⟨s, t, ht, rfl⟩ :=
        exists_sign_mul hx (not_le.1 fun h => hx' ⟨_, hc'.middle b _ h, rfl⟩)
      obtain ⟨b₀, s₀, hk⟩ := hc.surjective (k' b s)
      have h1 := real_sign_mul (s := s₀) (hc.arcSigns_pos (σ := σ) hφ hL b₀ (mul_mem_Ioo s₀ ht))
      rw [← real_inner_smul_left, ← hc.deriv_ray b₀ s₀ ht, hk, hc'.deriv_ray b s ht,
        real_inner_smul_left, hc.ends b₀ s₀ t ht, hk, ← hc'.ends b s t ht,
        hf b₀ s₀ b s hk] at h1
      rcases Int.units_eq_one_or s with rfl | rfl <;> simpa using h1)
  refine ⟨τ, hτ, fun τ' h => huniq τ' ⟨h, fun b x hx => ?_⟩⟩
  have he : arcSigns φ c' N τ' = f := Compatible.left_unique hc
    (compatible_of_directionsAgree hφ hc hL hc' hN h).symm hf.symm
  exact he ▸ hc'.arcSigns_pos hφ hN b hx

omit hφ in
/-- Agreement of signs outside the slab is symmetric. -/
lemma DirectionsAgree.symm (h : DirectionsAgree φ L N σ τ) : DirectionsAgree φ N L τ σ := by
  rintro p ⟨z, hz, rfl⟩ hp
  rw [real_inner_comm]
  exact h _ ⟨z, (mem_support_iff_of_agreesWith hL hN (hc.diff_slab_eq hc') hp).1 hz, rfl⟩ hp

/-- Sums over signs of two links whose arcs' signs correspond agree. -/
theorem sum_arcSigns_eq {R : Type*} [AddCommMonoid R] {P Q : (Bool → ℤˣ) → Prop}
    [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ e f, Compatible k k' e f → (P e ↔ Q f))
    (hP : ∀ e, P e → ∃ f, Compatible k k' e f) (hQ : ∀ f, Q f → ∃ e, Compatible k k' e f)
    {F : (Fin L.numComponents → ℤˣ) → R} {G : (Fin N.numComponents → ℤˣ) → R}
    (hFG : ∀ σ τ, DirectionsAgree φ L N σ τ → P (arcSigns φ c L σ) → F σ = G τ) :
    ∑ σ with P (arcSigns φ c L σ), F σ = ∑ τ with Q (arcSigns φ c' N τ), G τ := by
  have hex : ∀ σ, P (arcSigns φ c L σ) → ∃! τ, DirectionsAgree φ L N σ τ := fun σ h =>
    (hP _ h).elim fun f hf => existsUnique_directionsAgree hφ hc hL hc' hN hf
  refine Finset.sum_bij (fun σ hσ => (hex σ (Finset.mem_filter.1 hσ).2).choose) (fun σ hσ => ?_)
    (fun σ₁ h₁ σ₂ h₂ e => ?_) (fun τ hτ => ?_)
    fun σ hσ => hFG σ _ (hex σ (Finset.mem_filter.1 hσ).2).choose_spec.1 (Finset.mem_filter.1 hσ).2
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hPQ _ _ (compatible_of_directionsAgree hφ hc hL
      hc' hN (hex σ (Finset.mem_filter.1 hσ).2).choose_spec.1)).1 (Finset.mem_filter.1 hσ).2⟩
  · have a₁ := (hex σ₁ (Finset.mem_filter.1 h₁).2).choose_spec.1.symm hc hL hc' hN
    have a₂ := (hex σ₂ (Finset.mem_filter.1 h₂).2).choose_spec.1.symm hc hL hc' hN
    exact (existsUnique_directionsAgree hφ hc' hN hc hL
      (compatible_of_directionsAgree hφ hc' hN hc hL a₁)).unique a₁ (e ▸ a₂)
  · obtain ⟨e, he⟩ := hQ _ (Finset.mem_filter.1 hτ).2
    obtain ⟨σ, hσ, -⟩ := existsUnique_directionsAgree hφ hc' hN hc hL he.symm
    have h := hσ.symm hc' hN hc hL
    have hPσ := (hPQ _ _ (compatible_of_directionsAgree hφ hc hL hc' hN h)).2
      (Finset.mem_filter.1 hτ).2
    exact ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hPσ⟩,
      ((hex σ hPσ).choose_spec.2 τ h).symm⟩

end Canon.Skein.WritheForm

end
