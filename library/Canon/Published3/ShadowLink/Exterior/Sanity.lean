import Canon.Lemmas.Links3.ShadowLink.Exterior
import Canon.Published3.ShadowLink.Exterior
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Tests for the exterior of a fundamental shadow link

The solid is the permutohedron; the complement of every fundamental shadow link has an octahedral
decomposition, which tells the layers apart; the exterior is compact and has a boundary.
-/

namespace Published3.ShadowLinkSanity

open Set FundamentalShadowLink ShadowLink

/-- A sum over the corners in the order of a permutation. -/
theorem sum_perm (τ : Equiv.Perm (Fin 4)) (f : Fin 4 → ℝ) :
    ∑ i, f i = f (τ 0) + f (τ 1) + f (τ 2) + f (τ 3) := by
  rw [← Equiv.sum_comp τ f, Fin.sum_univ_four]

/-- **Property.** The solid is the convex hull of the 24 permutations of the point
`(0, 1/6, 1/3, 1/2)`: the permutohedron, which is the truncated octahedron. -/
theorem truncatedOctahedron_eq_convexHull : truncatedOctahedron =
    convexHull ℝ (range fun (σ : Equiv.Perm (Fin 4)) (i : Fin 4) => ((σ i : ℕ) : ℝ) / 6) := by
  apply Subset.antisymm
  · rintro p ⟨⟨hp1, hp2⟩, hs⟩
    by_contra hp
    have hc : IsClosed (convexHull ℝ
        (range fun (σ : Equiv.Perm (Fin 4)) (i : Fin 4) => ((σ i : ℕ) : ℝ) / 6)) :=
      (finite_range _).isClosed_convexHull ℝ
    obtain ⟨f, u, hu, hup⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hc hp
    set c : Fin 4 → ℝ := fun i => f (Pi.single i 1) with hcdef
    have hf : ∀ x, f x = ∑ i, x i * c i := fun x => by
      conv_lhs => rw [← Finset.univ_sum_single x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcdef, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    set τ := Tuple.sort c
    have hm : Monotone (c ∘ τ) := Tuple.monotone_sort c
    have h1 : c (τ 0) ≤ c (τ 1) := hm (by decide)
    have h2 : c (τ 1) ≤ c (τ 2) := hm (by decide)
    have h3 : c (τ 2) ≤ c (τ 3) := hm (by decide)
    have hv := hu _ (subset_convexHull ℝ _ (mem_range_self τ.symm))
    rw [hf, sum_perm τ] at hv hup
    simp only [Equiv.symm_apply_apply] at hv
    rw [sum_perm τ] at hs
    have key : c (τ 1) / 6 + c (τ 2) / 3 + c (τ 3) / 2 -
        (p (τ 0) * c (τ 0) + p (τ 1) * c (τ 1) + p (τ 2) * c (τ 2) + p (τ 3) * c (τ 3)) =
        (c (τ 1) - c (τ 0)) * p (τ 0) + (c (τ 2) - c (τ 1)) * (5 / 6 - (p (τ 2) + p (τ 3))) +
          (c (τ 3) - c (τ 2)) * (1 / 2 - p (τ 3)) := by
      linear_combination (-c (τ 1)) * hs
    have k1 := mul_nonneg (sub_nonneg.2 h1) (hp1 (τ 0)).1
    have k2 := mul_nonneg (sub_nonneg.2 h2)
      (sub_nonneg.2 (hp2 (τ 2) (τ 3) (τ.injective.ne (by decide))))
    have k3 := mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 (hp1 (τ 3)).2)
    norm_num at hv
    linarith
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨σ, rfl⟩
      refine ⟨⟨fun i => ?_, fun i j hij => ?_⟩, ?_⟩
      · have : ((σ i : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ (σ i).2
        constructor <;> [positivity; linarith]
      · have h1 : (σ i : ℕ) + (σ j : ℕ) ≤ 5 := by
          have := Fin.val_ne_of_ne (σ.injective.ne hij)
          omega
        have h2 : ((σ i : ℕ) : ℝ) + ((σ j : ℕ) : ℝ) ≤ 5 := by exact_mod_cast h1
        linarith
      · rw [Equiv.sum_comp σ fun i : Fin 4 => ((i : ℕ) : ℝ) / 6, Fin.sum_univ_four]
        norm_num
    · rintro p ⟨⟨hp1, hp2⟩, hp⟩ q ⟨⟨hq1, hq2⟩, hq⟩ a b ha hb hab
      have hle : ∀ {s t c : ℝ}, s ≤ c → t ≤ c → a * s + b * t ≤ c := fun {s t c} h1 h2 => by
        calc a * s + b * t ≤ a * c + b * c :=
              add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
          _ = c := by rw [← add_mul, hab, one_mul]
      refine ⟨⟨fun i => ⟨?_, hle (hp1 i).2 (hq1 i).2⟩, fun i j hij => ?_⟩, ?_⟩
      · exact add_nonneg (mul_nonneg ha (hp1 i).1) (mul_nonneg hb (hq1 i).1)
      · refine le_of_eq_of_le ?_ (hle (hp2 i j hij) (hq2 i j hij))
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hp, hq, mul_one, hab]

/-- **Non-example.** The vertices of the octahedron are cut off: the middle of an edge of the
tetrahedron is no point of the solid. -/
theorem edgeMiddle_notMem : ![1 / 2, 1 / 2, 0, 0] ∉ truncatedOctahedron := fun h => by
  have := h.1.2 0 1 (by decide)
  norm_num at this

/-- The centre of the solid. -/
noncomputable def centre : truncatedOctahedron :=
  ⟨fun _ => 1 / 4, ⟨fun _ => by norm_num, fun _ _ _ => by norm_num⟩, by norm_num⟩

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- Inner points of the blocks in different layers are different. -/
theorem layer_eq_of_mk_eq {v w : Fin g} {q r : Block} {b c : Bool}
    (h0 : ∀ i, q.1 i ≠ 0) (h1 : ∀ i, q.1 i ≠ 2 / 3)
    (h : Quot.mk D.Glued (v, q, b) = Quot.mk D.Glued (w, r, c)) : b = c := by
  rcases D.mk_eq_mk_iff.1 h with h | ⟨i, hi, -⟩
  · exact h.2.2.resolve_right fun ⟨i, hi⟩ => h0 i hi
  · exact absurd hi (h1 i)

/-- The centres of the octahedra lie in the interior of the exterior. -/
theorem centre_mem (v : Fin g) (b : Bool) :
    Quot.mk (IsGlued D) (v, centre, b) ∈ (boundary D)ᶜ := fun h => by
  obtain ⟨i, j, -, e⟩ := (mk_mem_boundary_iff D _).1 h
  norm_num [centre] at e

/-- **Example.** The complement of every fundamental shadow link has an octahedral decomposition:
the theorem of Costantino and Thurston. -/
theorem exists_decomposition : ∃ h, IsOctahedralDecomposition D h :=
  exists_isOctahedralDecomposition D

/-- **Property.** A point in no square and in no hexagon at a corner is a point of both octahedra of
its block exactly when it lies in a hexagon on a face. -/
theorem mk_layers_eq_iff (v : Fin g) (p : truncatedOctahedron) (h2 : ∀ i, p.1 i ≠ 1 / 2)
    (h3 : ∀ i j, i ≠ j → p.1 i + p.1 j ≠ 5 / 6) :
    (Quot.mk (IsGlued D) (v, p, true) : Exterior D) = Quot.mk (IsGlued D) (v, p, false) ↔
      ∃ i, p.1 i = 0 := by
  refine ⟨fun h => ?_, fun ⟨i, hi⟩ => Quot.sound (Or.inl ⟨rfl, rfl, i, hi⟩)⟩
  by_contra! h0
  have hp : ∀ b, Quot.mk (IsGlued D) (v, p, b) ∈ (boundary D)ᶜ := fun b hb => by
    obtain ⟨i, j, hij, e⟩ := (mk_mem_boundary_iff D _).1 hb
    exact h3 i j hij e
  obtain ⟨f, hf⟩ := exists_isOctahedralDecomposition D
  obtain ⟨q, hq, hq'⟩ := hf v p true (hp true)
  obtain ⟨r, hr, -⟩ := hf v p false (hp false)
  have : (⟨_, hp true⟩ : ↥(boundary D)ᶜ) = ⟨_, hp false⟩ := Subtype.ext h
  rw [this, hr] at hq
  simpa using layer_eq_of_mk_eq D (fun i e => h0 i ((hq' i).1.1 e))
    (fun i e => h2 i ((hq' i).2.1 e)) hq.symm

/-- **Property.** The exterior is compact. -/
theorem compactSpace_exterior : CompactSpace (Exterior D) := by
  have : CompactSpace truncatedOctahedron := isCompact_iff_compactSpace.1 (by
    rw [truncatedOctahedron_eq_convexHull]
    exact (finite_range _).isCompact_convexHull ℝ)
  exact inferInstanceAs (CompactSpace (Quot (IsGlued D)))

/-- **Property.** The exterior has a boundary. -/
theorem boundary_nonempty : (boundary D).Nonempty := by
  have h : ∀ i j : Fin 4, i ≠ j → ((i : ℕ) : ℝ) + ((j : ℕ) : ℝ) ≤ 5 := fun i j hij => by
    have : (i : ℕ) + (j : ℕ) ≤ 5 := by
      have := Fin.val_ne_of_ne hij
      omega
    exact_mod_cast this
  let p : truncatedOctahedron := ⟨fun i => (i : ℕ) / 6, ⟨fun i => ⟨by positivity, by
    have : ((i : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ i.2
    linarith⟩, fun i j hij => by linarith [h i j hij]⟩, by
      rw [Fin.sum_univ_four]; norm_num⟩
  refine ⟨Quot.mk _ (⟨0, D.pos⟩, p, true), (mk_mem_boundary_iff D _).2 ⟨2, 3, by decide, ?_⟩⟩
  simp only [p]
  norm_num

/-- The exchange of the two layers. -/
def flip : Exterior D → Exterior D :=
  Quot.map (fun x : Fin g × truncatedOctahedron × Bool => (x.1, x.2.1, !x.2.2)) fun x y h => by
    rcases h with h | ⟨i, h1, h2, h3, h4⟩
    · exact Or.inl h
    · refine Or.inr ⟨i, h1, h2, h3, ?_⟩
      simp only [h4]
      split_ifs <;> rfl

/-- The exchange of the layers is its own inverse. -/
theorem flip_flip (x : Exterior D) : flip D (flip D x) = x := by
  obtain ⟨⟨v, p, b⟩, rfl⟩ := Quot.exists_rep x
  exact congrArg (fun b => Quot.mk (IsGlued D) (v, p, b)) (Bool.not_not b)

/-- The exchange of the layers is continuous. -/
theorem continuous_flip : Continuous (flip D) :=
  isQuotientMap_quot_mk.continuous_iff.2 (continuous_quot_mk.comp
    (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_of_discreteTopology (f := not)).comp (continuous_snd.comp continuous_snd)))))

/-- The exchange of the layers keeps the boundary. -/
theorem flip_mem_iff (x : Exterior D) : x ∈ (boundary D)ᶜ ↔ flip D x ∈ (boundary D)ᶜ := by
  obtain ⟨x, rfl⟩ := Quot.exists_rep x
  exact not_congr ((mk_mem_boundary_iff D x).trans
    (mk_mem_boundary_iff D (x.1, x.2.1, !x.2.2)).symm)

/-- The exchange of the two layers on the interior of the exterior. -/
def flipInterior : ↥(boundary D)ᶜ ≃ₜ ↥(boundary D)ᶜ :=
  Homeomorph.subtype ⟨⟨flip D, flip D, flip_flip D, flip_flip D⟩, continuous_flip D,
    continuous_flip D⟩ (flip_mem_iff D)

/-- **Non-example.** An octahedral decomposition is none any more after the exchange of the two
layers. -/
theorem not_isOctahedralDecomposition_flip {f : ↥(boundary D)ᶜ ≃ₜ ↥D.linkᶜ}
    (hf : IsOctahedralDecomposition D f) :
    ¬IsOctahedralDecomposition D ((flipInterior D).trans f) := fun h => by
  obtain ⟨q, hq, hq'⟩ := hf ⟨0, D.pos⟩ centre true (centre_mem D _ true)
  obtain ⟨r, hr, -⟩ := h ⟨0, D.pos⟩ centre false (centre_mem D _ false)
  have e : (f ⟨_, centre_mem D ⟨0, D.pos⟩ true⟩ : D.Space) =
      Quot.mk D.Glued (⟨0, D.pos⟩, r, false) := hr
  rw [hq] at e
  have := layer_eq_of_mk_eq D (fun i e => ?_) (fun i e => ?_) e
  · simp at this
  · have := (hq' i).1.1 e
    norm_num [centre] at this
  · have := (hq' i).2.1 e
    norm_num [centre] at this

end Published3.ShadowLinkSanity
