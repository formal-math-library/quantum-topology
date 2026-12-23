import Canon.Lemmas.Skein.Stated.OneStrand
import Canon.Skein.Stated.Frobenius
import Canon.Skein.Algebra.Azumaya
import Mathlib.RingTheory.SimpleRing.Congr

noncomputable section

open Set unitInterval
open scoped Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

namespace ModelWithCorners

/-- On a manifold without boundary no component has a boundary circle: `n_c = 0`. -/
theorem componentBoundaryCount_of_boundaryless [BoundarylessManifold 𝓝 F]
    (c : ConnectedComponents F) : 𝓝.componentBoundaryCount c = 0 := by
  rw [componentBoundaryCount, Nat.card_eq_zero]
  left
  constructor
  rintro ⟨C, x, hx, -⟩
  rw [Boundaryless.boundary_eq_empty] at hx
  exact Set.notMem_empty x hx

/-- A witness bounds the genus: if the interior of `c` is `Σ_g ∖ V` with `|V| = n_c`, then
`g_c ≤ g`. -/
theorem componentGenus_le (c : ConnectedComponents F) {g : ℕ} (V : Finset (ClosedSurface g))
    (hV : V.card = 𝓝.componentBoundaryCount c)
    (h : Nonempty (↥({x | ConnectedComponents.mk x = c} ∩ 𝓝.interior F) ≃ₜ
      FiniteTypeSurface g V)) : 𝓝.componentGenus c ≤ g :=
  Nat.sInf_le ⟨V, hV, h⟩

/-- A boundaryless component homeomorphic to the sphere `Σ₀` has genus `0`. -/
theorem componentGenus_eq_zero_of_sphere [BoundarylessManifold 𝓝 F] (c : ConnectedComponents F)
    (h : Nonempty (↥{x : F | ConnectedComponents.mk x = c} ≃ₜ ClosedSurface 0)) :
    𝓝.componentGenus c = 0 := by
  obtain ⟨φ⟩ := h
  let ψ : ClosedSurface 0 ≃ₜ FiniteTypeSurface 0 ∅ :=
    { toFun := fun x => ⟨x, Finset.notMem_empty x⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine Nat.eq_zero_of_le_zero (componentGenus_le c ∅ ?_ ⟨?_⟩)
  · rw [componentBoundaryCount_of_boundaryless, Finset.card_empty]
  · exact ((Homeomorph.setCongr (by rw [𝓝.interior_eq_univ, inter_univ])).trans φ).trans ψ

end ModelWithCorners

namespace ArcMarkedSurface

section FramedPower

open TwoStrands (mid oneStrand oneStrand_band_fst)

variable {S : ArcMarkedSurface 𝓝 F} {L L' : S.StatedTangle} {N : ℕ}

/-- The middle curve of the band of an arc is its core. -/
theorem Tangle.ribbonMap_mid (L : S.Tangle) (k : L.κ) (t : I) :
    L.ribbonMap (.inr (k, t, mid)) = L.core (.inl (k, t)) :=
  congrArg (fun s => L.arc k (s, t, mid)) (Subtype.ext (by norm_num [FramedLink.band, mid]))

/-- If both ends of `α` lie on one edge, then in `α^{(N)}` all copies of the higher end lie above
all copies of the lower end. -/
theorem StatedTangle.IsFramedPower.end_lt (h : L.IsFramedPower N L') :
    ∃ (k₀ : L.κ) (e : Fin N ≃ L'.κ), ∀ (a : S.Edge) (b b' : Bool),
      (L.core (.inl (k₀, cond b 1 0))).1 ∈ range (S.edge a) →
      (L.core (.inl (k₀, cond b' 1 0))).1 ∈ range (S.edge a) →
      (L.core (.inl (k₀, cond b 1 0))).2 < (L.core (.inl (k₀, cond b' 1 0))).2 →
      ∀ i j, (L'.core (.inl (e i, cond b 1 0))).2 < (L'.core (.inl (e j, cond b' 1 0))).2 := by
  obtain ⟨-, k₀, e, w, h⟩ := h
  refine ⟨k₀, e, fun a b b' hb hb' hlt i j => ?_⟩
  simp only [← Tangle.ribbonMap_mid, (h _).1] at hlt ⊢
  have hband : Continuous FramedLink.band := by unfold FramedLink.band; fun_prop
  have hcont (b : Bool) : Continuous fun s => (L.ribbonMap (.inr (k₀, cond b 1 0, s))).2 :=
    continuous_snd.comp ((L.arc k₀).continuous.comp (by fun_prop))
  by_contra hge
  obtain ⟨x, hx⟩ := intermediate_value_univ₂ (a := (mid, mid)) (b := (w i mid, w j mid))
    ((hcont b).comp continuous_fst) ((hcont b').comp continuous_snd) hlt.le (not_lt.1 hge)
  refine L.heights_ne k₀ b k₀ b' a ?_ hb hb' _ _ hx
  rintro ⟨⟩
  exact lt_irrefl _ hlt

/-- `α^{(0)}` is the empty tangle: no arc and no closed component. -/
theorem StatedTangle.IsFramedPower.isEmpty_of_zero (h : L.IsFramedPower 0 L') :
    IsEmpty L'.κ ∧ IsEmpty L'.link.ι := by
  obtain ⟨h₁, k₀, e, -⟩ := h
  exact ⟨e.symm.isEmpty, h₁⟩

/-- `α^{(1)} = α`: a tangle that is one arc is its own first framed power, whatever its framing. -/
theorem StatedTangle.isFramedPower_one_self [IsEmpty L.link.ι] [Unique L.κ] :
    L.IsFramedPower 1 L :=
  ⟨inferInstance, default, Equiv.ofUnique _ _, fun _ => id, fun _ => ⟨fun _ _ => rfl, rfl⟩⟩

/-- The copies keep to the band of `α`. -/
theorem StatedTangle.IsFramedPower.ribbon_subset (h : L.IsFramedPower N L') :
    L'.ribbon ⊆ L.ribbon := by
  obtain ⟨hι, k₀, e, w, h⟩ := h
  rintro x (⟨k, -⟩ | ⟨k, s, t, rfl⟩)
  · exact hι.elim k
  · obtain ⟨i, rfl⟩ := e.surjective k
    exact Or.inr ⟨k₀, w i s, t, ((h i).1 t s).symm⟩

/-- The copies have the framing of `α`: the first framed power of an arc whose band turns away from
the vertical is not the arc with the same core and a vertical band. -/
theorem StatedTangle.not_isFramedPower_one_vertical (s s' : Unit → Bool → ℤˣ) :
    ¬ (⟨oneStrand false true, s⟩ : TwoStrands.square.StatedTangle).IsFramedPower 1
      ⟨oneStrand false false, s'⟩ := by
  rintro ⟨-, ⟨⟩, e, w, h⟩
  have key (s : I) : ((w 0 s : ℝ) - 1 / 2) = 0 := by
    have h := congrArg (fun x => (x.1.1 : ℝ)) ((h 0).1 mid s)
    have h' := (oneStrand_band_fst false false (FramedLink.band s) mid).symm.trans
      (h.trans (oneStrand_band_fst false true (FramedLink.band (w 0 s)) mid))
    simp only [cond_false, cond_true, FramedLink.band, mid] at h'
    linarith
  have h01 : w 0 0 = w 0 1 := Subtype.ext (by linarith [key 0, key 1])
  have h := ((h 0).1 mid 0).trans ((congrArg _ (by rw [h01])).trans ((h 0).1 mid 1).symm)
  have h := congrArg (fun p : Unit × I × I × I => (p.2.1 : ℝ))
    ((oneStrand false false).injective (a₁ := (_, FramedLink.band 0, mid, mid))
      (a₂ := (_, FramedLink.band 1, mid, mid)) h)
  norm_num [FramedLink.band] at h

/-- Two arcs `k₁` and `k₂` of which the first one lies below the second one with both ends (as in
the product `α²`, for an arc `α` with both ends on one edge) are not the copies of `α` in a framed
power: there the lower end of each copy lies below the higher end of the other. -/
theorem StatedTangle.not_isFramedPower_of_stacked (a : S.Edge) (b b' : Bool)
    (hα : ∀ k, (L.core (.inl (k, cond b 1 0))).1 ∈ range (S.edge a) ∧
      (L.core (.inl (k, cond b' 1 0))).1 ∈ range (S.edge a) ∧
      (L.core (.inl (k, cond b' 1 0))).2 < (L.core (.inl (k, cond b 1 0))).2) (k₁ k₂ : L'.κ)
    (hstack : (L'.core (.inl (k₁, cond b 1 0))).2 < (L'.core (.inl (k₂, cond b' 1 0))).2) :
    ¬ L.IsFramedPower N L' := by
  intro h
  obtain ⟨k₀, e, h⟩ := h.end_lt
  have h := h a b' b (hα k₀).2.1 (hα k₀).1 (hα k₀).2.2 (e.symm k₂) (e.symm k₁)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  exact lt_asymm h hstack

/-- The `i`-th of `N` strips of the width of an arc, as in `FramedLink.parallelCopy`: the bands of
the strips lie side by side in the band of the arc. -/
def powerStrip (N : ℕ) (i : Fin N) : C(I, I) where
  toFun r := ⟨((N : ℝ) - 1 + 2 * (i : ℕ) + r) / (4 * N - 3), by
    have hi : ((i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast i.2
    have hd : (0 : ℝ) < 4 * N - 3 := by linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
    exact ⟨div_nonneg (by linarith [r.2.1, Nat.cast_nonneg (α := ℝ) (i : ℕ)]) hd.le,
      (div_le_one hd).2 (by linarith [r.2.2])⟩⟩

theorem powerStrip_injective (N : ℕ) :
    Function.Injective fun p : Fin N × I => powerStrip N p.1 p.2 := by
  rintro ⟨i, r⟩ ⟨j, r'⟩ h
  have hi : ((i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast i.2
  have hd : (4 * (N : ℝ) - 3) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
  have h := (div_left_inj' hd).1 (congrArg Subtype.val h)
  dsimp only at h
  obtain hij | rfl | hij := lt_trichotomy i j
  · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
    linarith [r.2.2, r'.2.1]
  · exact Prod.ext rfl (Subtype.ext (by linarith))
  · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hij
    linarith [r.2.1, r'.2.2]

theorem exists_band_eq_powerStrip (N : ℕ) (i : Fin N) (s : I) :
    ∃ s', powerStrip N i (FramedLink.band s) = FramedLink.band s' := by
  have hi : ((i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast i.2
  have hi0 := Nat.cast_nonneg (α := ℝ) (i : ℕ)
  have hd : (0 : ℝ) < 4 * N - 3 := by linarith
  refine ⟨⟨(4 * (i : ℕ) + s) / (4 * N - 3), div_nonneg (by linarith [s.2.1]) hd.le,
    (div_le_one hd).2 (by linarith [s.2.2])⟩, Subtype.ext ?_⟩
  change ((N : ℝ) - 1 + 2 * (i : ℕ) + (1 + 2 * s) / 4) / (4 * N - 3) =
    (1 + 2 * ((4 * (i : ℕ) + s) / (4 * N - 3))) / 4
  rw [div_eq_iff hd.ne']
  linear_combination -(1 / 2) * div_mul_cancel₀ (4 * ((i : ℕ) : ℝ) + s) hd.ne'

/-- Every arc of a stated tangle has an `N`-th framed power, for every `N`. -/
theorem StatedTangle.exists_isFramedPower (L : S.StatedTangle) (k₀ : L.κ) (N : ℕ) :
    ∃ L', L.IsFramedPower N L' := by
  have hinj : Function.Injective fun p : Fin N × (I × I × I) =>
      L.arc k₀ (powerStrip N p.1 p.2.1, p.2.2) := by
    rintro ⟨i, r, y⟩ ⟨j, r', y'⟩ h
    have h := congrArg Prod.snd (L.injective (a₁ := (k₀, _)) (a₂ := (k₀, _)) h)
    obtain ⟨h, rfl⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (powerStrip_injective N (a₁ := (i, r)) (a₂ := (j, r')) h)
    rfl
  have hend (r : I) (e : Bool) : (L.arc k₀ (r, cond e 1 0, mid)).1 =
      (L.arc k₀ (mid, cond e 1 0, mid)).1 := L.end_vertical k₀ e r
  choose w hw using exists_band_eq_powerStrip N
  refine ⟨{
    link := FramedLink.empty _
    κ := Fin N
    arc := fun i => (L.arc k₀).comp ⟨fun y => (powerStrip N i y.1, y.2), by fun_prop⟩
    injective := hinj
    disjoint := fun k => Empty.elim k
    link_mem := fun k => Empty.elim k
    arc_mem := fun i y => L.arc_mem k₀ (powerStrip N i y.1, y.2)
    end_mem := fun i e s => L.end_mem k₀ e (powerStrip N i s)
    end_vertical := fun i e s => (hend _ e).trans (hend _ e).symm
    end_up := fun i e s s' h => L.end_up k₀ e ?_
    heights_ne := fun i e j e' b hne h h' s s' => ?_
    state := fun _ => L.state k₀ }, (inferInstance : IsEmpty Empty), k₀, Equiv.refl _, w,
    fun i => ⟨fun t s => congrArg (fun r => L.arc k₀ (r, t, mid)) (hw i s), rfl⟩⟩
  · have hi : ((i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast i.2
    have hd : (0 : ℝ) < 4 * N - 3 := by linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
    have h : (s : ℝ) < s' := h
    exact Subtype.coe_lt_coe.1 ((div_lt_div_iff_of_pos_right hd).2 (by linarith))
  · intro he
    have he : (L.arc k₀ (powerStrip N i (FramedLink.band s), cond e 1 0, mid)).2 =
      (L.arc k₀ (powerStrip N j (FramedLink.band s'), cond e' 1 0, mid)).2 := he
    by_cases hee : e = e'
    · subst hee
      have := (L.end_up k₀ e).injective (congrArg Subtype.val he)
      have := powerStrip_injective N (a₁ := (i, _)) (a₂ := (j, _)) this
      exact hne (by rw [(Prod.mk.inj this).1])
    · rw [hw, hw] at he
      exact L.heights_ne k₀ e k₀ e' b (by rintro ⟨⟩; exact hee rfl)
        (hend _ e ▸ h : (L.arc k₀ (mid, cond e 1 0, mid)).1 ∈ _)
        (hend _ e' ▸ h' : (L.arc k₀ (mid, cond e' 1 0, mid)).1 ∈ _) _ _ he

end FramedPower

variable (S : ArcMarkedSurface 𝓝 F)

/-- The empty marked surface has `D_∅ = 1`. -/
theorem piDegreeFormula_of_isEmpty [IsEmpty F] (N : ℕ) : S.piDegreeFormula N = 1 := by
  have : IsEmpty (ConnectedComponents F) := ⟨fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact isEmptyElim x⟩
  exact finprod_of_isEmpty _

/-- A small surface has `D_Σ = 1`. -/
theorem piDegreeFormula_of_isSmall (h : S.IsSmall) (N : ℕ) : S.piDegreeFormula N = 1 := by
  simp [piDegreeFormula, h.2]

/-- A connected non-small surface of genus `g` with `n` boundary components and `a` edges has
`D_Σ = N^{3g - 3 + n + a}`. -/
theorem piDegreeFormula_of_connected [ConnectedSpace F] (c : ConnectedComponents F)
    (hc : ¬ S.IsSmallComponent c) (N g n a : ℕ) (hg : 𝓝.componentGenus c = g)
    (hn : 𝓝.componentBoundaryCount c = n) (ha : S.componentEdgeCount c = a) :
    S.piDegreeFormula N = N ^ (3 * g + n + a - 3) := by
  have : Unique (ConnectedComponents F) := uniqueOfSubsingleton c
  rw [piDegreeFormula, finprod_unique, Subsingleton.elim (default : ConnectedComponents F) c]
  simp [hc, hg, hn, ha]

/-- The bigon (a disc with two boundary edges) is not small. -/
theorem not_isSmall_of_isBigon [ConnectedSpace F] (h : S.IsBigon) : ¬ S.IsSmall := by
  rintro ⟨-, hs⟩
  obtain ⟨hE, -⟩ : Nat.card S.Edge = 2 ∧ _ := h
  obtain ⟨x⟩ := (inferInstance : Nonempty F)
  have hcard : S.componentEdgeCount (ConnectedComponents.mk x) = 2 := by
    rw [componentEdgeCount, ← hE]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _)
  rcases hs (ConnectedComponents.mk x) with ⟨h1, -⟩ | ⟨h0, -⟩ <;> omega

/-- `|A_c|` counts only the edges in `c`: it is `0` on a component that no edge starts in. -/
theorem componentEdgeCount_eq_zero (c : ConnectedComponents F)
    (h : ∀ a, ConnectedComponents.mk (S.edge a 0) ≠ c) : S.componentEdgeCount c = 0 := by
  rw [componentEdgeCount, Nat.card_eq_zero]
  exact Or.inl ⟨fun a => h a.1 a.2⟩

section Central

variable {S} {v : F}

/-- The trivial representation is central at every inner puncture. -/
theorem isCentralAtInnerPuncture_one (p : S.innerPunctures) :
    IsCentralAtInnerPuncture (1 : FundamentalGroup F v →* Matrix.SpecialLinearGroup (Fin 2) ℂ) p :=
  fun _ _ _ _ => Subgroup.one_mem _

/-- Holonomy `-id` along every peripheral loop `δ · c · δ⁻¹` of `p` is central. -/
theorem isCentralAtInnerPuncture_of_neg
    (ρ : FundamentalGroup F v →* Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : S.innerPunctures)
    (h : ∀ (w : F) (δ : Path v w) (c : Path w w),
      (∃ e : Circle ≃ₜ p.1, ∀ t : I, c t = e (Circle.exp (2 * Real.pi * t))) →
        ((ρ (FundamentalGroup.fromPath ⟦(δ.trans c).trans δ.symm⟧) :
          Matrix (Fin 2) (Fin 2) ℂ)) = -1) :
    IsCentralAtInnerPuncture ρ p := by
  intro w δ c hc
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  refine ⟨-1, by simp, ?_⟩
  rw [h w δ c hc]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

/-- Unipotent holonomy `[[1, 1], [0, 1]]` (trace `2`) along a peripheral loop of `p` is not
central. -/
theorem not_isCentralAtInnerPuncture_of_unipotent
    (ρ : FundamentalGroup F v →* Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : S.innerPunctures)
    (w : F) (δ : Path v w) (c : Path w w)
    (hc : ∃ e : Circle ≃ₜ p.1, ∀ t : I, c t = e (Circle.exp (2 * Real.pi * t)))
    (h : ((ρ (FundamentalGroup.fromPath ⟦(δ.trans c).trans δ.symm⟧) :
      Matrix (Fin 2) (Fin 2) ℂ)) = !![1, 1; 0, 1]) :
    ¬ IsCentralAtInnerPuncture ρ p := by
  intro hcen
  obtain ⟨r, -, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp (hcen w δ c hc)
  have h01 := congrFun (congrFun hr 0) 1
  rw [h] at h01
  simp at h01

/-- At a basepoint `v` off `p` (as every basepoint of the source is: it lies on an edge), a
representation with unipotent holonomy along a peripheral loop of `p` is still not central. -/
theorem not_isCentralAtInnerPuncture_of_not_mem
    (ρ : FundamentalGroup F v →* Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : S.innerPunctures)
    (_hv : v ∉ p.1) (w : F) (δ : Path v w) (c : Path w w)
    (hc : ∃ e : Circle ≃ₜ p.1, ∀ t : I, c t = e (Circle.exp (2 * Real.pi * t)))
    (h : ((ρ (FundamentalGroup.fromPath ⟦(δ.trans c).trans δ.symm⟧) :
      Matrix (Fin 2) (Fin 2) ℂ)) = !![1, 1; 0, 1]) :
    ¬ IsCentralAtInnerPuncture ρ p :=
  not_isCentralAtInnerPuncture_of_unipotent ρ p w δ c hc h

/-- Centrality at `p` does not depend on the basepoint: if `ρ'` at `v'` is `ρ` transported along
a path `η` from `v` to `v'` (`ρ'(γ) = ρ(η · γ · η⁻¹)`), then `ρ'` is central at `p` iff `ρ` is. -/
theorem isCentralAtInnerPuncture_iff_of_path {v' : F} (η : Path v v')
    (ρ : FundamentalGroup F v →* Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (ρ' : FundamentalGroup F v' →* Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : S.innerPunctures)
    (hρ : ∀ γ : Path v' v', ρ' (FundamentalGroup.fromPath ⟦γ⟧) =
      ρ (FundamentalGroup.fromPath ⟦(η.trans γ).trans η.symm⟧)) :
    IsCentralAtInnerPuncture ρ' p ↔ IsCentralAtInnerPuncture ρ p := by
  constructor
  · intro h w δ c hc
    have h' := h w (η.symm.trans δ) c hc
    rw [hρ] at h'
    convert h' using 3
    show Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
    simp [Path.trans_symm, Path.symm_symm, ← Path.Homotopic.Quotient.trans_assoc]
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  · intro h w δ c hc
    rw [hρ]
    convert h w (η.trans δ) c hc using 3
    show Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
    simp [Path.trans_symm]

end Central

end ArcMarkedSurface

namespace Subring

/-- The zero ideal of `ℚ` is maximal but lies over the non-maximal zero ideal of `ℤ ⊆ ℚ`. -/
theorem bot_not_mem_lyingOverMaximal_bot :
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℚ) ∉ (⊥ : Subring ℚ).lyingOverMaximal := by
  intro h
  change (Ideal.comap (⊥ : Subring ℚ).subtype ⊥).IsMaximal at h
  rw [Ideal.comap_bot_of_injective _ Subtype.val_injective, ← Ring.isField_iff_maximal_bot] at h
  obtain ⟨y, hy⟩ := h.mul_inv_cancel (a := (2 : (⊥ : Subring ℚ))) fun h2 => by
    have := congrArg Subtype.val h2
    norm_num at this
  obtain ⟨n, hn⟩ := Subring.mem_bot.mp y.2
  have h1 := congrArg Subtype.val hy
  simp only [Subring.coe_mul, ← hn] at h1
  have h2 : (2 * n : ℤ) = 1 := by exact_mod_cast h1
  omega

/-- For `Z` integral over `Z₀`, every maximal ideal of `Z` lies over a maximal ideal of `Z₀`
(`X̂ ⊆ X̂_b`), and `π_b = PrimeSpectrum.comap` extends `π`. -/
theorem toPrimeSpectrum_mem_lyingOverMaximal {Z : Type*} [CommRing Z] (Z₀ : Subring Z)
    (hZ : Z₀.subtype.IsIntegral) (x : MaximalSpectrum Z) :
    x.toPrimeSpectrum ∈ Z₀.lyingOverMaximal ∧
      (PrimeSpectrum.comap Z₀.subtype x.toPrimeSpectrum).asIdeal =
        (Z₀.contractMaximal hZ x).asIdeal :=
  ⟨by have := x.isMaximal; exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' _ hZ x.asIdeal,
    rfl⟩

/-- Lying over: for `Z` integral over `Z₀`, `π : MaxSpec Z → MaxSpec Z₀` is surjective. -/
theorem contractMaximal_surjective {Z : Type*} [CommRing Z] (Z₀ : Subring Z)
    (hZ : Z₀.subtype.IsIntegral) : Function.Surjective (Z₀.contractMaximal hZ) := by
  intro y
  have : Algebra.IsIntegral Z₀ Z := ⟨hZ⟩
  have := y.isMaximal
  obtain ⟨Q, hQ, hQy⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Z) y.asIdeal
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp Subtype.val_injective]; exact bot_le)
  exact ⟨⟨Q, hQ⟩, MaximalSpectrum.ext hQy⟩

/-- Degenerate case `Z₀ = Z`: `π : MaxSpec Z → MaxSpec ⊤` is a bijection. -/
theorem contractMaximal_top_bijective {Z : Type*} [CommRing Z]
    (hZ : (⊤ : Subring Z).subtype.IsIntegral) :
    Function.Bijective ((⊤ : Subring Z).contractMaximal hZ) := by
  have hs : Function.Surjective (⊤ : Subring Z).subtype := fun z => ⟨⟨z, trivial⟩, rfl⟩
  refine ⟨fun x y hxy => MaximalSpectrum.ext ?_, contractMaximal_surjective _ hZ⟩
  have h := congrArg (fun m => m.asIdeal.map (⊤ : Subring Z).subtype) hxy
  simpa only [contractMaximal, Ideal.map_comap_of_surjective _ hs] using h

end Subring

namespace Ring

/-- If `2 = 1 + 1 ∈ 𝔪_x` then `Z(x) = ℚ / 𝔪_x ℚ = 0`, although `Z₀ / 𝔪_x` is a field. -/
theorem centerFiber_subsingleton_rat (Z₀ : Subring (Subring.center ℚ)) (x : MaximalSpectrum Z₀)
    (h2 : (1 + 1 : Z₀) ∈ x.asIdeal) : Subsingleton (CenterFiber ℚ Z₀ x) := by
  rw [Ideal.Quotient.subsingleton_iff]
  refine Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ h2) ?_
  rw [map_add, map_one]
  exact IsUnit.of_mul_eq_one ⟨1 / 2, Subring.mem_center_iff.mpr fun _ => mul_comm _ _⟩
    (Subtype.ext (show ((1 + 1) * (1 / 2) : ℚ) = 1 by norm_num))

/-- If `2 = 1 + 1 ∈ 𝔪_x` then the fibre algebra `ℚ / 𝔪_x ℚ` is `0`. -/
theorem fiberAlgebra_subsingleton_rat (Z₀ : Subring (Subring.center ℚ)) (x : MaximalSpectrum Z₀)
    (h2 : (1 + 1 : Z₀) ∈ x.asIdeal) : Subsingleton (FiberAlgebra ℚ Z₀ x) := by
  have h0 : (RingQuot.mkRingHom _ (1 + 1 : ℚ) : FiberAlgebra ℚ Z₀ x) = 0 := by
    rw [← map_zero (RingQuot.mkRingHom _)]
    exact RingQuot.mkRingHom_rel
      ⟨⟨Z₀.subtype (1 + 1 : Z₀), Ideal.mem_map_of_mem _ h2, by simp⟩, rfl⟩
  apply subsingleton_of_zero_eq_one
  calc (0 : FiberAlgebra ℚ Z₀ x)
      = RingQuot.mkRingHom _ (1 + 1 : ℚ) * RingQuot.mkRingHom _ (1 / 2 : ℚ) := by
        rw [h0, zero_mul]
    _ = 1 := by rw [← map_mul]; norm_num

/-- For commutative `R` and `x̂ ∈ MaxSpec Z(R)`, `R / x̂R = Z/x̂` is not `0`. -/
theorem centralQuotient_nontrivial {R : Type*} [CommRing R]
    (x : MaximalSpectrum (Subring.center R)) : Nontrivial (CentralQuotient R x.asIdeal) := by
  let ψ : R →+* Subring.center R :=
    { toFun := fun r => ⟨r, Subring.mem_center_iff.mpr fun _ => mul_comm _ _⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let φ : R →+* Subring.center R ⧸ x.asIdeal := (Ideal.Quotient.mk x.asIdeal).comp ψ
  have hφ : ∀ ⦃a b : R⦄, ((∃ z ∈ x.asIdeal, a = (z : R)) ∧ b = 0) → φ a = φ b := by
    rintro a b ⟨⟨z, hz, rfl⟩, rfl⟩
    rw [map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hz
  have : Nontrivial (Subring.center R ⧸ x.asIdeal) :=
    Ideal.Quotient.nontrivial_iff.mpr x.isMaximal.ne_top
  refine ⟨⟨0, 1, fun h => ?_⟩⟩
  have := congrArg (RingQuot.lift ⟨φ, hφ⟩) h
  simp at this

/-- Degenerate case `J = ⊤`: `R / ⊤R = 0`. -/
theorem centralQuotient_top_subsingleton (R : Type*) [Ring R] :
    Subsingleton (CentralQuotient R ⊤) := by
  have h : (RingQuot.mkRingHom _ (1 : R) : CentralQuotient R ⊤) = RingQuot.mkRingHom _ 0 :=
    RingQuot.mkRingHom_rel ⟨⟨1, Submodule.mem_top, rfl⟩, rfl⟩
  rw [map_one, map_zero] at h
  exact subsingleton_of_zero_eq_one h.symm

/-- For `Z₀ = Z(R)`, the extension of `𝔪_x` to the centre is maximal. -/
theorem isMaximal_map_top_subtype {R : Type*} [Ring R]
    (x : MaximalSpectrum (⊤ : Subring (Subring.center R))) :
    (x.asIdeal.map (⊤ : Subring (Subring.center R)).subtype).IsMaximal := by
  have hs : Function.Surjective (⊤ : Subring (Subring.center R)).subtype :=
    fun z => ⟨⟨z, trivial⟩, rfl⟩
  refine (Ideal.map_eq_top_or_isMaximal_of_surjective _ hs x.isMaximal).resolve_left fun h => ?_
  have hc := Ideal.comap_map_of_surjective _ hs x.asIdeal
  rw [h, Ideal.comap_top, ← RingHom.ker_eq_comap_bot,
    (RingHom.injective_iff_ker_eq_bot _).mp Subtype.val_injective, sup_bot_eq] at hc
  exact x.isMaximal.ne_top hc.symm

/-- For `Z₀ = Z(R)`, the centre fibre `Z(x)` is the residue field of `Z(R)` at `x`: not `0`. -/
theorem centerFiber_nontrivial_top {R : Type*} [Ring R]
    (x : MaximalSpectrum (⊤ : Subring (Subring.center R))) : Nontrivial (CenterFiber R ⊤ x) :=
  Ideal.Quotient.nontrivial_iff.mpr (isMaximal_map_top_subtype x).ne_top

/-- For commutative `R` and `Z₀ = Z(R) = R`, the fibre algebra `R / 𝔪_x R` is not `0`. -/
theorem fiberAlgebra_nontrivial_top {R : Type*} [CommRing R]
    (x : MaximalSpectrum (⊤ : Subring (Subring.center R))) : Nontrivial (FiberAlgebra R ⊤ x) :=
  centralQuotient_nontrivial ⟨_, isMaximal_map_top_subtype x⟩

end Ring

namespace StatedFrobeniusSanity

open FreeAlgebra

/-- In at most one variable a monic multilinear polynomial is `±` a single monomial, so it is not
an identity of a nontrivial ring: evaluated at `1` it gives `±1`. -/
theorem not_isPolynomialIdentity_of_le_one {R : Type*} [Ring R] [Nontrivial R] {d : ℕ}
    (hd : d ≤ 1) (f : FreeAlgebra ℤ (Fin d)) (hm : IsMultilinear f) (hmo : Monic f) :
    ¬ IsPolynomialIdentity R f := by
  intro hpi
  have hlift : ∀ (r : Fin d → R) (f : FreeAlgebra ℤ (Fin d)), lift ℤ r f =
      MonoidAlgebra.lift ℤ R (FreeMonoid (Fin d)) (FreeMonoid.lift r)
        (equivMonoidAlgebraFreeMonoid f) := by
    intro r f
    have h : (lift ℤ r : FreeAlgebra ℤ (Fin d) →ₐ[ℤ] R) = (MonoidAlgebra.lift ℤ R
        (FreeMonoid (Fin d)) (FreeMonoid.lift r)).comp equivMonoidAlgebraFreeMonoid.toAlgHom := by
      ext i
      simp [equivMonoidAlgebraFreeMonoid]
    exact DFunLike.congr_fun h f
  have : Subsingleton (Fin d) := Fin.subsingleton_iff_le_one.mpr hd
  obtain ⟨w, hw, -⟩ := hmo
  set g := (equivMonoidAlgebraFreeMonoid f).coeff with hg
  have hwmem : w ∈ g.support := Finsupp.mem_support_iff.mpr hw.ne_zero
  have hsupp : g.support ⊆ {w} := by
    intro v hv
    rw [Finset.mem_singleton]
    have hperm : v.toList.Perm w.toList := List.perm_iff_count.mpr fun i => by
      rw [hm i v hv, hm i w hwmem]
    exact FreeMonoid.toList.injective
      (List.ext_get hperm.length_eq fun _ _ _ => Subsingleton.elim _ _)
  have h1 : lift ℤ (fun _ => (1 : R)) f ∈ evalSet R f := ⟨_, rfl⟩
  rw [hpi, Set.mem_singleton_iff, hlift, MonoidAlgebra.lift_apply,
    ← hg, Finsupp.support_subset_singleton.mp hsupp, Finsupp.sum_single_index (by simp)] at h1
  simp only [FreeMonoid.lift_apply, List.map_const', List.prod_replicate, one_pow] at h1
  rcases Int.isUnit_iff.mp hw with h | h <;> simp [h] at h1

/-- The commutator `x₀x₁ - x₁x₀`: a monic multilinear identity, in `2` variables, of every
commutative ring. -/
theorem exists_commutator_polynomialIdentity {R : Type*} [CommRing R] :
    ∃ f : FreeAlgebra ℤ (Fin 2), IsMultilinear f ∧ Monic f ∧ IsPolynomialIdentity R f := by
  have hne : (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1) ≠ FreeMonoid.of 1 * FreeMonoid.of 0 :=
    fun h => by simpa using congrArg FreeMonoid.toList h
  have he : (equivMonoidAlgebraFreeMonoid
      (ι ℤ 0 * ι ℤ 1 - ι ℤ 1 * ι ℤ 0 : FreeAlgebra ℤ (Fin 2))).coeff =
      Finsupp.single (FreeMonoid.of 0 * FreeMonoid.of 1) 1 -
        Finsupp.single (FreeMonoid.of 1 * FreeMonoid.of 0) 1 := by
    simp [equivMonoidAlgebraFreeMonoid, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single]
  have hsupp : ∀ v ∈ (equivMonoidAlgebraFreeMonoid
      (ι ℤ 0 * ι ℤ 1 - ι ℤ 1 * ι ℤ 0 : FreeAlgebra ℤ (Fin 2))).coeff.support,
      v = FreeMonoid.of 0 * FreeMonoid.of 1 ∨ v = FreeMonoid.of 1 * FreeMonoid.of 0 := by
    classical
    intro v hv
    rw [he] at hv
    rcases Finset.mem_union.mp (Finsupp.support_sub hv) with h | h
    · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset h))
    · exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset h))
  refine ⟨ι ℤ 0 * ι ℤ 1 - ι ℤ 1 * ι ℤ 0, ?_, ?_, ?_⟩
  · intro i v hv
    rcases hsupp v hv with rfl | rfl <;> fin_cases i <;> rfl
  · refine ⟨FreeMonoid.of 0 * FreeMonoid.of 1, ?_, fun v hv => ?_⟩
    · rw [he]
      simp [hne.symm]
    · rcases hsupp v hv with rfl | rfl <;> simp
  · refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨0, by simp⟩, ?_⟩
    rintro _ ⟨r, rfl⟩
    simp [mul_comm]

end StatedFrobeniusSanity

namespace Ring

/-- Agreement of `Ring.piDegree` with Karuo–Korinman Definition 2.17 (`dim_{Q(Z)} = D²`) on a
nontrivial commutative ring, where the generic fibre over the centre has dimension `1`: the PI
degree is `1` (the commutator is a monic multilinear identity in `2` variables, and no monic
multilinear polynomial in fewer variables is an identity).
Catalogue: qt-def-pi-degree-3. -/
theorem piDegree_of_commRing_eq_one (R : Type*) [CommRing R] [Nontrivial R] :
    piDegree R = 1 := by
  have h2 : 2 ∈ {d : ℕ | ∃ f : FreeAlgebra ℤ (Fin d), FreeAlgebra.IsMultilinear f ∧
      FreeAlgebra.Monic f ∧ FreeAlgebra.IsPolynomialIdentity R f} :=
    StatedFrobeniusSanity.exists_commutator_polynomialIdentity
  have hle := Nat.sInf_le h2
  have hge : 2 ≤ sInf {d : ℕ | ∃ f : FreeAlgebra ℤ (Fin d), FreeAlgebra.IsMultilinear f ∧
      FreeAlgebra.Monic f ∧ FreeAlgebra.IsPolynomialIdentity R f} := by
    by_contra hlt
    obtain ⟨f, hm, hmo, hpi⟩ := Nat.sInf_mem ⟨2, h2⟩
    exact StatedFrobeniusSanity.not_isPolynomialIdentity_of_le_one (by omega) f hm hmo hpi
  rw [piDegree]
  omega

end Ring

