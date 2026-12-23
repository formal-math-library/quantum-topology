import Canon.Lemmas.ComplementaryLemmas.TorusFrame.Frame
import Canon.Topology.MappingClassGroup.Presentation

open CategoryTheory MonoidalCategory Limits Set Topology unitInterval

universe u v

noncomputable section

section Helpers

/-- The empty labeled surface: no points, no holes, no positive discs. -/
def LabeledSurface.presentationEmptySurface (C : Type v) : LabeledSurface.{u} C where
  carrier := PEmpty
  chartedSpace := ChartedSpace.empty _ _
  orientation :=
    { discs := ∅
      isEmbedding := by simp
      isotopy_mem := by simp
      covers := fun x => x.elim
      swap_notMem := by simp }
  label i := (ConnectedComponents.surjective_coe i).choose.1.elim
  point i := (ConnectedComponents.surjective_coe i).choose.1.elim
  mk_point i := (ConnectedComponents.surjective_coe i).choose.1.elim

end Helpers

namespace LabeledSurface

open scoped Manifold

variable {C : Type v}

/-- The empty surface is not a `Σ_{g,n}` (a `Σ_{g,n}` is connected, hence nonempty). -/
theorem not_isOfType_empty (g n : ℕ) : ¬ (presentationEmptySurface.{u} C).IsOfType g n := fun h => by
  obtain ⟨x⟩ := h.1.toNonempty
  exact x.elim

/-- The genus and the number of holes of a `Σ_{g,n}` are determined by the surface. -/
theorem IsOfType.unique {S : LabeledSurface.{u} C} {g n g' n' : ℕ} (h : S.IsOfType g n)
    (h' : S.IsOfType g' n') : g = g' ∧ n = n' := by
  obtain ⟨-, -, hn, -, -, hr⟩ := h
  obtain ⟨-, -, hn', -, -, hr'⟩ := h'
  obtain rfl : n = n' := hn.symm.trans hn'
  exact ⟨by omega, rfl⟩

/-- The range of a positive chart is open. -/
theorem IsPositiveChart.isOpen_range {S : LabeledSurface.{u} C} {X : Type*} [TopologicalSpace X]
    {U : Set X} {d : C(I × I, X)} {Ψ : U → S} (h : S.IsPositiveChart d Ψ) : IsOpen (range Ψ) :=
  h.1.isOpen_range

/-- A chart positive for a liftable disc `d` is not positive for its mirror `d ∘ swap`. -/
theorem IsPositiveChart.not_mirror {S : LabeledSurface.{u} C} {X : Type*} [TopologicalSpace X]
    {U : Set X} {d : C(I × I, X)} {Ψ : U → S} (φ : C(I × I, U)) (hφ : ∀ p, (φ p : X) = d p)
    (h : S.IsPositiveChart d Ψ) : ¬ S.IsPositiveChart (d.comp ⟨Prod.swap, continuous_swap⟩) Ψ := by
  rintro ⟨e', he'⟩
  obtain ⟨e, he⟩ := h
  exact S.orientation.swap_notMem _ (he φ hφ) (he' (φ.comp ⟨Prod.swap, continuous_swap⟩)
    fun p => hφ _)

/-- Distinct model hole centres are at distance at least `1`. -/
theorem one_le_norm_natCast_sub {n : ℕ} {k k' : Fin n} (h : k ≠ k') :
    1 ≤ ‖((k : ℕ) + 1 : ℂ) - ((k' : ℕ) + 1 : ℂ)‖ := by
  have e : ((k : ℕ) + 1 : ℂ) - ((k' : ℕ) + 1 : ℂ) = (((k : ℤ) - (k' : ℤ) : ℤ) : ℂ) := by
    push_cast; ring
  rw [e, Complex.norm_intCast]
  have : (k : ℤ) - (k' : ℤ) ≠ 0 := by
    intro h'; apply h; ext; omega
  exact_mod_cast Int.one_le_abs this

/-- The hole chart satisfies the closure law: the closure
of the image of the ring `1/4 < |z - (k+1)| ≤ 3/8` is that image together with the hole `e k`. -/
theorem IsHoleChart.closure_image {S : LabeledSurface.{u} C} {n : ℕ}
    {e : Fin n ≃ ConnectedComponents ((𝓡∂ 2).boundary S)}
    {Ψ : {z : ℂ | ∀ k : Fin n, (1 / 4 : ℝ) < ‖z - ((k : ℕ) + 1 : ℂ)‖} → S}
    (h : S.IsHoleChart e Ψ) (k : Fin n) :
    closure (Ψ '' {z | ‖(z : ℂ) - ((k : ℕ) + 1 : ℂ)‖ ≤ 3 / 8}) =
      Ψ '' {z | ‖(z : ℂ) - ((k : ℕ) + 1 : ℂ)‖ ≤ 3 / 8} ∪
        Subtype.val '' (ConnectedComponents.mk ⁻¹' {e k}) := by
  obtain ⟨-, Ψ', hΨ', hext, hk⟩ := h
  rw [← (hk k).1]
  set c : ℂ := (k : ℕ) + 1
  set K : Set {z : ℂ | ∀ k : Fin n, (1 / 4 : ℝ) ≤ ‖z - ((k : ℕ) + 1 : ℂ)‖} :=
    {z | ‖(z : ℂ) - c‖ ≤ 3 / 8}
  have hK : IsCompact K := by
    rw [IsEmbedding.subtypeVal.isCompact_iff]
    have : Subtype.val '' K = Metric.closedBall c (3 / 8) ∩
        {z : ℂ | ∀ k : Fin n, (1 / 4 : ℝ) ≤ ‖z - ((k : ℕ) + 1 : ℂ)‖} := by
      ext z
      simp only [K, mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right,
        Metric.mem_closedBall, dist_eq_norm, mem_inter_iff]
      tauto
    rw [this]
    refine (isCompact_closedBall c (3 / 8)).inter_right ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le continuous_const (by fun_prop)
  have hsplit : Ψ' '' K = Ψ '' {z | ‖(z : ℂ) - c‖ ≤ 3 / 8} ∪
      Ψ' '' {z | ‖(z : ℂ) - c‖ = 1 / 4} := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      by_cases ho : ∀ k' : Fin n, (1 / 4 : ℝ) < ‖(z : ℂ) - ((k' : ℕ) + 1 : ℂ)‖
      · exact Or.inl ⟨⟨z, ho⟩, hz, (hext z ⟨z, ho⟩ rfl).symm⟩
      · push Not at ho
        obtain ⟨k', hk'⟩ := ho
        have heq : ‖(z : ℂ) - ((k' : ℕ) + 1 : ℂ)‖ = 1 / 4 := le_antisymm hk' (z.2 k')
        obtain rfl : k' = k := by
          by_contra hne
          have h1 := one_le_norm_natCast_sub hne
          have h2 : ‖((k' : ℕ) + 1 : ℂ) - c‖ ≤ ‖(z : ℂ) - ((k' : ℕ) + 1 : ℂ)‖ + ‖(z : ℂ) - c‖ := by
            calc ‖((k' : ℕ) + 1 : ℂ) - c‖ = ‖((z : ℂ) - c) - ((z : ℂ) - ((k' : ℕ) + 1 : ℂ))‖ := by
                  congr 1; ring
              _ ≤ _ := (norm_sub_le _ _).trans (by rw [add_comm])
          have hz' : ‖(z : ℂ) - c‖ ≤ 3 / 8 := hz
          linarith
        exact Or.inr ⟨z, heq, rfl⟩
    · rintro _ (⟨w, hw, rfl⟩ | ⟨z, hz, rfl⟩)
      · refine ⟨⟨w, fun k' => (w.2 k').le⟩, hw, hext _ w rfl⟩
      · refine ⟨z, ?_, rfl⟩
        show ‖(z : ℂ) - c‖ ≤ 3 / 8
        rw [show ‖(z : ℂ) - c‖ = 1 / 4 from hz]; norm_num
  rw [← hsplit]
  apply Subset.antisymm
  · exact closure_minimal (hsplit ▸ subset_union_left) (hK.image hΨ'.continuous).isClosed
  · rw [hsplit]
    refine union_subset subset_closure ?_
    have hcl : {z : {z : ℂ | ∀ k : Fin n, (1 / 4 : ℝ) ≤ ‖z - ((k : ℕ) + 1 : ℂ)‖} |
        ‖(z : ℂ) - c‖ = 1 / 4} ⊆ closure {z | (∀ k' : Fin n, (1 / 4 : ℝ) <
          ‖(z : ℂ) - ((k' : ℕ) + 1 : ℂ)‖) ∧ ‖(z : ℂ) - c‖ ≤ 3 / 8} := by
      intro z hz
      rw [Metric.mem_closure_iff]
      intro ε hε
      set t : ℝ := min ε 1 / 2
      have ht0 : 0 < t := by positivity
      have ht1 : t ≤ 1 / 2 := by
        have := min_le_right ε 1; simp only [t]; linarith
      have htε : t < ε := by
        have := min_le_left ε 1; simp only [t]; linarith
      set b : ℂ := c + (1 + t) * ((z : ℂ) - c)
      have hb : ‖b - c‖ = (1 + t) / 4 := by
        simp only [b, add_sub_cancel_left, norm_mul]
        rw [show ‖(z : ℂ) - c‖ = 1 / 4 from hz, show (1 + (t : ℂ)) = ((1 + t : ℝ) : ℂ) by
          push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        ring
      have hbo : ∀ k' : Fin n, (1 / 4 : ℝ) < ‖b - ((k' : ℕ) + 1 : ℂ)‖ := by
        intro k'
        by_cases hkk : k' = k
        · subst hkk; rw [hb]; linarith
        · have h1 := one_le_norm_natCast_sub hkk
          have h2 : ‖((k' : ℕ) + 1 : ℂ) - c‖ ≤ ‖b - ((k' : ℕ) + 1 : ℂ)‖ + ‖b - c‖ := by
            calc ‖((k' : ℕ) + 1 : ℂ) - c‖ = ‖(b - c) - (b - ((k' : ℕ) + 1 : ℂ))‖ := by
                  congr 1; ring
              _ ≤ _ := (norm_sub_le _ _).trans (by rw [add_comm])
          rw [hb] at h2
          linarith
      refine ⟨⟨b, fun k' => (hbo k').le⟩, ⟨hbo, ?_⟩, ?_⟩
      · show ‖b - c‖ ≤ 3 / 8
        rw [hb]; linarith
      · rw [Subtype.dist_eq, dist_eq_norm]
        show ‖(z : ℂ) - b‖ < ε
        rw [show (z : ℂ) - b = -(t * ((z : ℂ) - c)) by simp only [b]; ring, norm_neg, norm_mul,
          show ‖(z : ℂ) - c‖ = 1 / 4 from hz, Complex.norm_of_nonneg ht0.le]
        linarith
    refine (image_mono hcl).trans ((image_closure_subset_closure_image hΨ'.continuous).trans
      (closure_mono ?_))
    rintro _ ⟨z, ⟨hzo, hz⟩, rfl⟩
    exact ⟨⟨z, hzo⟩, hz, (hext z ⟨z, hzo⟩ rfl).symm⟩

/-- Each hole of `Σ` lies in the closure of a hole chart. -/
theorem IsHoleChart.hole_subset {S : LabeledSurface.{u} C} {n : ℕ}
    {e : Fin n ≃ ConnectedComponents ((𝓡∂ 2).boundary S)}
    {Ψ : {z : ℂ | ∀ k : Fin n, (1 / 4 : ℝ) < ‖z - ((k : ℕ) + 1 : ℂ)‖} → S}
    (h : S.IsHoleChart e Ψ) (k : Fin n) :
    Subtype.val '' (ConnectedComponents.mk ⁻¹' {e k}) ⊆ closure (range Ψ) :=
  (subset_union_right.trans (h.closure_image k).symm.subset).trans
    (closure_mono (image_subset_range _ _))

/-- The range of a hole chart is open. -/
theorem IsHoleChart.isOpen_range {S : LabeledSurface.{u} C} {n : ℕ}
    {e : Fin n ≃ ConnectedComponents ((𝓡∂ 2).boundary S)}
    {Ψ : {z : ℂ | ∀ k : Fin n, (1 / 4 : ℝ) < ‖z - ((k : ℕ) + 1 : ℂ)‖} → S}
    (h : S.IsHoleChart e Ψ) : IsOpen (range Ψ) :=
  h.1.isOpen_range

/-- The identity model transports to the identity class. -/
theorem isChartClass_refl (S : LabeledSurface.{u} C) {X : Type*} [TopologicalSpace X] {U : Set X}
    (Ψ : U → S) : S.IsChartClass Ψ (Homeomorph.refl X) 1 :=
  ⟨𝟙 S, toSurf.map_id S, fun _ _ => rfl, fun z z' h => by
    rw [show z' = z from Subtype.ext h]; rfl⟩

/-- A model preserving the chart domain determines its chart class. -/
theorem IsChartClass.unique {S : LabeledSurface.{u} C} {X : Type*} [TopologicalSpace X]
    {U : Set X} {Ψ : U → S} {h : X ≃ₜ X} (hU : ∀ z : U, h z ∈ U) {x y : MappingClassGroup S}
    (hx : S.IsChartClass Ψ h x) (hy : S.IsChartClass Ψ h y) : x = y := by
  obtain ⟨f, hf, hf1, hf2⟩ := hx
  obtain ⟨f', hf', hf1', hf2'⟩ := hy
  have key : f = f' := by
    apply LabeledSurface.Hom.ext
    apply Homeomorph.ext
    intro p
    by_cases hp : p ∈ closure (range Ψ)
    · refine Set.EqOn.closure ?_ f.toHomeomorph.continuous f'.toHomeomorph.continuous hp
      rintro _ ⟨z, rfl⟩
      rw [hf2 z ⟨h z, hU z⟩ rfl, hf2' z ⟨h z, hU z⟩ rfl]
    · rw [hf1 p hp, hf1' p hp]
  apply Iso.ext
  rw [← hf, ← hf', key]

/-- Agreement with Canon's Dehn twist: a chart class of the inverse annulus twist along an annulus
`ψ` has a representative that is the inverse Dehn twist `(Homeomorph.dehnTwist hψ).symm`. -/
theorem IsChartClass.exists_eq_dehnTwist_symm {S : LabeledSurface.{u} C}
    {ψ : UnitAddCircle × ℝ → S} (hψ : IsOpenEmbedding ψ) {x : MappingClassGroup S}
    (hx : S.IsChartClass (fun z : (univ : Set (UnitAddCircle × ℝ)) => ψ z)
      Homeomorph.annulusTwist.symm x) :
    ∃ f : S ⟶ S, toSurf.map f = x.hom ∧ f.toHomeomorph = (Homeomorph.dehnTwist hψ).symm := by
  obtain ⟨f, hf, h1, h2⟩ := hx
  have hr : range (fun z : (univ : Set (UnitAddCircle × ℝ)) => ψ z) = range ψ := by
    ext; simp
  rw [hr] at h1
  have hD : ∀ p, (Homeomorph.dehnTwist hψ).symm p =
      Function.extend ψ (ψ ∘ Homeomorph.annulusTwist.symm) id p := fun _ => rfl
  have on : EqOn f.toHomeomorph (Homeomorph.dehnTwist hψ).symm (range ψ) := by
    rintro _ ⟨z, rfl⟩
    rw [hD, hψ.injective.extend_apply, Function.comp_apply,
      h2 ⟨z, trivial⟩ ⟨Homeomorph.annulusTwist.symm z, trivial⟩ rfl]
  refine ⟨f, hf, Homeomorph.ext fun p => ?_⟩
  by_cases hp : p ∈ closure (range ψ)
  · exact on.closure f.toHomeomorph.continuous (Homeomorph.dehnTwist hψ).symm.continuous hp
  · rw [h1 p hp, hD, Function.extend_apply' _ _ _ fun ⟨z, hz⟩ => hp (subset_closure ⟨z, hz⟩)]
    rfl

/-- `M_{0,0}` (the sphere) has no generators. -/
theorem sphereGenerators_zero (S : LabeledSurface.{u} C)
    (Ψ : {z : ℂ | ∀ k : Fin 0, (1 / 4 : ℝ) < ‖z - ((k : ℕ) + 1 : ℂ)‖} → S) :
    S.sphereGenerators Ψ = ∅ := by
  ext x
  simp only [sphereGenerators, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro (⟨i, hi, -⟩ | ⟨k, -⟩)
  · omega
  · exact k.elim0

/-- The only generator of `M_{0,1}` is the inverse boundary twist `R₁` (there is no braiding). -/
theorem sphereGenerators_one (S : LabeledSurface.{u} C)
    (Ψ : {z : ℂ | ∀ k : Fin 1, (1 / 4 : ℝ) < ‖z - ((k : ℕ) + 1 : ℂ)‖} → S)
    {x : ExtendedMappingClassGroup S} (hx : x ∈ S.sphereGenerators Ψ) :
    S.unlabel.IsChartClass Ψ (Homeomorph.holeTwist 0) x := by
  rcases hx with ⟨i, hi, -⟩ | ⟨k, hk⟩
  · omega
  · rw [Subsingleton.elim k 0] at hk
    exact hk

/-- No two annuli cross once on the empty surface (it has no positive discs). -/
theorem not_crossOnce_empty (ψ₁ ψ₂ : UnitAddCircle × ℝ → presentationEmptySurface.{u} C) :
    ¬ (presentationEmptySurface.{u} C).CrossOnce ψ₁ ψ₂ := fun ⟨_, hφ, _⟩ => hφ

/-- Annuli crossing once have cores meeting in at most one point. -/
theorem CrossOnce.subsingleton {S : LabeledSurface.{u} C} {ψ₁ ψ₂ : UnitAddCircle × ℝ → S}
    (h : S.CrossOnce ψ₁ ψ₂) : (ψ₁ '' univ ×ˢ {1 / 2} ∩ ψ₂ '' univ ×ˢ {1 / 2}).Subsingleton := by
  obtain ⟨φ, -, -, -, h⟩ := h
  intro p hp q hq
  obtain ⟨a, ha, rfl⟩ := h hp
  obtain ⟨b, hb, rfl⟩ := h hq
  rw [show a = b from Prod.ext (Subtype.ext (ha.1.trans hb.1.symm))
    (Subtype.ext (ha.2.trans hb.2.symm))]

/-- A surface of type `Σ_{0,n}` carries no torus frame. -/
theorem IsTorusFrame.not_sphere {S : LabeledSurface.{u} C} {n : ℕ}
    {e : Fin n ≃ ConnectedComponents ((𝓡∂ 2).boundary S)}
    {Ψ : {z : ℂ | ∀ k : Fin n, (1 / 4 : ℝ) < ‖z - ((k : ℕ) + 1 : ℂ)‖} → S}
    {δ β : UnitAddCircle × ℝ → S} {γ : Fin n → UnitAddCircle × ℝ → S}
    (h : S.IsTorusFrame e Ψ δ β γ) : ¬ S.IsOfType 0 n := fun h0 =>
  absurd (h.1.unique h0).1 one_ne_zero

/-- The separation clause at `j = 0`: `δ ∪ γ₀` separates no two hole rings. This alone does not
make `γ₀` parallel to `δ` (a `γ₀` cobounding with `δ` an annulus round every hole satisfies it);
the side law does, see `IsTorusFrame.not_joined_zero`. -/
theorem IsTorusFrame.joined_zero {S : LabeledSurface.{u} C} {n : ℕ}
    {e : Fin n ≃ ConnectedComponents ((𝓡∂ 2).boundary S)}
    {Ψ : {z : ℂ | ∀ k : Fin n, (1 / 4 : ℝ) < ‖z - ((k : ℕ) + 1 : ℂ)‖} → S}
    {δ β : UnitAddCircle × ℝ → S} {γ : Fin n → UnitAddCircle × ℝ → S}
    (h : S.IsTorusFrame e Ψ δ β γ) (j k l : Fin n) (hj : (j : ℕ) = 0)
    (x : S) (hx : x ∈ Ψ '' {z | ‖(z : ℂ) - ((k : ℕ) + 1 : ℂ)‖ ≤ 3 / 8})
    (y : S) (hy : y ∈ Ψ '' {z | ‖(z : ℂ) - ((l : ℕ) + 1 : ℂ)‖ ≤ 3 / 8}) :
    JoinedIn (δ '' univ ×ˢ {1 / 2} ∪ γ j '' univ ×ˢ {1 / 2})ᶜ x y :=
  (h.2.2.2.2.2.2.2.1 j k l x hx y hy).2 (by simp [Fin.lt_def, hj])

/-- Side law at `j = 0` (`n ≥ 1`): no hole ring is joined to `δ (0, 1)` off the cores of `δ` and
`γ₀`, so the region between `δ` and `γ₀` on that side holds no hole and `γ₀` is parallel to `δ`. -/
theorem IsTorusFrame.not_joined_zero {S : LabeledSurface.{u} C} {n : ℕ}
    {e : Fin n ≃ ConnectedComponents ((𝓡∂ 2).boundary S)}
    {Ψ : {z : ℂ | ∀ k : Fin n, (1 / 4 : ℝ) < ‖z - ((k : ℕ) + 1 : ℂ)‖} → S}
    {δ β : UnitAddCircle × ℝ → S} {γ : Fin n → UnitAddCircle × ℝ → S}
    (h : S.IsTorusFrame e Ψ δ β γ) (j k : Fin n) (hj : (j : ℕ) = 0)
    (x : S) (hx : x ∈ Ψ '' {z | ‖(z : ℂ) - ((k : ℕ) + 1 : ℂ)‖ ≤ 3 / 8}) :
    ¬ JoinedIn (δ '' univ ×ˢ {1 / 2} ∪ γ j '' univ ×ˢ {1 / 2})ᶜ (δ (0, 1)) x := fun hJ => by
  have := ((h.2.2.2.2.2.2.2.2 j k x hx).1.1 hJ)
  rw [Fin.lt_def] at this
  omega

/-- Side law: `δ ∪ γ_j` separates the two sides `δ (0, 1)` and `δ (0, 0)` of `δ`'s core (given a
point of a hole ring `k ≥ j`), so `γ_j` is not null-homologous in the closed torus. -/
theorem IsTorusFrame.not_joined_sides {S : LabeledSurface.{u} C} {n : ℕ}
    {e : Fin n ≃ ConnectedComponents ((𝓡∂ 2).boundary S)}
    {Ψ : {z : ℂ | ∀ k : Fin n, (1 / 4 : ℝ) < ‖z - ((k : ℕ) + 1 : ℂ)‖} → S}
    {δ β : UnitAddCircle × ℝ → S} {γ : Fin n → UnitAddCircle × ℝ → S}
    (h : S.IsTorusFrame e Ψ δ β γ) (j k : Fin n) (hk : j ≤ k)
    (x : S) (hx : x ∈ Ψ '' {z | ‖(z : ℂ) - ((k : ℕ) + 1 : ℂ)‖ ≤ 3 / 8}) :
    ¬ JoinedIn (δ '' univ ×ˢ {1 / 2} ∪ γ j '' univ ×ˢ {1 / 2})ᶜ (δ (0, 1)) (δ (0, 0)) :=
  fun hJ => absurd ((h.2.2.2.2.2.2.2.2 j k x hx).1.1
    (hJ.trans ((h.2.2.2.2.2.2.2.2 j k x hx).2.2 hk))) (not_lt.2 hk)

open ComplementaryLemmas.TorusFrame in
/-- The torus without `n` open discs carries a torus frame, for every `n` and every labeling of its
boundary circles. -/
theorem isTorusFrame_surface {n : ℕ} (label : Fin n → C) :
    (surface label).IsTorusFrame (circles n) (holeChart label) (delta label) (beta label)
      (gamma label) := by
  refine ⟨type_surface label, ⟨positive_holeChart label, exists_closedHoleChart label⟩, ?_,
    cross_delta_beta label, disjoint_closure_holeChart label, fun j =>
      ⟨disjoint_delta_gamma label j, cross_gamma_beta label j, holeChart_mem_core_gamma_iff label⟩,
    fun j j' h => disjoint_gamma label h, fun j k l x hx y hy => joinedIn_rings label hx hy,
    fun j k x hx => ⟨joinedIn_right label hx, joinedIn_left label hx⟩⟩
  rintro _ (rfl | rfl | ⟨j, rfl⟩)
  exacts [positive_delta label, positive_beta label, positive_gamma label j]

/-- Each `γ_j` of a torus frame meets `β` in exactly one point. -/
theorem IsTorusFrame.existsUnique_mem_gamma_beta {S : LabeledSurface.{u} C} {n : ℕ}
    {e : Fin n ≃ ConnectedComponents ((𝓡∂ 2).boundary S)}
    {Ψ : {z : ℂ | ∀ k : Fin n, (1 / 4 : ℝ) < ‖z - ((k : ℕ) + 1 : ℂ)‖} → S}
    {δ β : UnitAddCircle × ℝ → S} {γ : Fin n → UnitAddCircle × ℝ → S}
    (h : S.IsTorusFrame e Ψ δ β γ) (j : Fin n) :
    ∃! p, p ∈ γ j '' univ ×ˢ {1 / 2} ∩ β '' univ ×ˢ {1 / 2} := by
  have hc := (h.2.2.2.2.2.1 j).2.1
  obtain ⟨φ, -, h₁, h₂, -⟩ := id hc
  let m : I × I := (⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩)
  exact ⟨φ m, ⟨h₁ m rfl, h₂ m rfl⟩, fun q hq => hc.subsingleton hq ⟨h₁ m rfl, h₂ m rfl⟩⟩

/-- The braiding `ω_i` fixes the core of `γ_j` in the hole chart for `j ≠ i + 1`: only the curve
between the two exchanged holes is moved, so `γ_j` does not wind around the holes. -/
theorem IsTorusFrame.holeBraiding_eq {S : LabeledSurface.{u} C} {n : ℕ}
    {e : Fin n ≃ ConnectedComponents ((𝓡∂ 2).boundary S)}
    {Ψ : {z : ℂ | ∀ k : Fin n, (1 / 4 : ℝ) < ‖z - ((k : ℕ) + 1 : ℂ)‖} → S}
    {δ β : UnitAddCircle × ℝ → S} {γ : Fin n → UnitAddCircle × ℝ → S}
    (h : S.IsTorusFrame e Ψ δ β γ) (i : ℕ) (j : Fin n) (hj : (j : ℕ) ≠ i + 1)
    (z : {z : ℂ | ∀ k : Fin n, (1 / 4 : ℝ) < ‖z - ((k : ℕ) + 1 : ℂ)‖})
    (hz : Ψ z ∈ γ j '' univ ×ˢ {1 / 2}) : Homeomorph.holeBraiding i z = z := by
  have hre : (z : ℂ).re = (j : ℕ) + 1 / 2 := ((h.2.2.2.2.2.1 j).2.2 z).1 hz
  have fix : ∀ (c : ℝ) (a r₀ r₁ : ℝ), r₀ < r₁ → r₁ ≤ |(z : ℂ).re - c| →
      Homeomorph.spin (c : ℂ) a r₀ r₁ z = z := fun c a r₀ r₁ h01 hr => by
    have hn : r₁ - ‖(z : ℂ) - c‖ ≤ 0 := by
      have := Complex.abs_re_le_norm ((z : ℂ) - c)
      rw [Complex.sub_re, Complex.ofReal_re] at this
      linarith
    show (c : ℂ) + Complex.exp (((a * max 0 (min ((r₁ - ‖(z : ℂ) - c‖) / (r₁ - r₀)) 1) : ℝ) : ℂ)
      * Complex.I) * ((z : ℂ) - c) = z
    rw [max_eq_left (min_le_of_left_le (div_nonpos_of_nonpos_of_nonneg hn (by linarith)))]
    simp
  have far : ∀ m : ℤ, (1 / 2 : ℝ) ≤ |(m : ℝ) + 1 / 2| := fun m => by
    rcases le_or_gt 0 m with hm | hm
    · have : (0 : ℝ) ≤ m := by exact_mod_cast hm
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
      rw [abs_of_nonpos (by linarith)]
      linarith
  have f1 := fix ((i : ℝ) + 1) (-Real.pi) (1 / 4) (3 / 8) (by norm_num) (by
    have := far ((j : ℕ) - i - 1)
    push_cast at this
    rw [hre, show ((j : ℕ) : ℝ) + 1 / 2 - (i + 1) = ((j : ℕ) : ℝ) - i - 1 + 1 / 2 by ring]
    linarith)
  have f2 := fix ((i : ℝ) + 2) (-Real.pi) (1 / 4) (3 / 8) (by norm_num) (by
    have := far ((j : ℕ) - i - 2)
    push_cast at this
    rw [hre, show ((j : ℕ) : ℝ) + 1 / 2 - (i + 2) = ((j : ℕ) : ℝ) - i - 2 + 1 / 2 by ring]
    linarith)
  have f3 := fix ((i : ℝ) + 3 / 2) Real.pi (3 / 4) 1 (by norm_num) (by
    have hne : ((j : ℕ) : ℤ) - (i + 1) ≠ 0 := by omega
    rw [hre, show ((j : ℕ) : ℝ) + 1 / 2 - (i + 3 / 2) = ((((j : ℕ) : ℤ) - (i + 1) : ℤ) : ℝ) by
      push_cast; ring, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hne)
  push_cast at f1 f2 f3
  simp only [Homeomorph.holeBraiding, Homeomorph.trans_apply]
  rw [f1, f2, f3]

/-- The generator `S = (T_δ T_β T_δ)⁻¹` lies in the generating set and, when the twists satisfy
the braid relation, `(ST)³ = S²`. -/
theorem torusGenerators_S {S : LabeledSurface.{u} C} {n : ℕ}
    {Ψ : {z : ℂ | ∀ k : Fin n, (1 / 4 : ℝ) < ‖z - ((k : ℕ) + 1 : ℂ)‖} → S}
    {δ β : UnitAddCircle × ℝ → S} {γ : Fin n → UnitAddCircle × ℝ → S}
    {t b : ExtendedMappingClassGroup S}
    (ht : S.unlabel.IsChartClass (fun z : (univ : Set (UnitAddCircle × ℝ)) => δ z)
      Homeomorph.annulusTwist.symm t)
    (hb : S.unlabel.IsChartClass (fun z : (univ : Set (UnitAddCircle × ℝ)) => β z)
      Homeomorph.annulusTwist.symm b) (hbr : t * b * t = b * t * b) :
    (t * b * t)⁻¹ ∈ S.torusGenerators Ψ δ β γ ∧ ((t * b * t)⁻¹ * t) ^ 3 = ((t * b * t)⁻¹) ^ 2 := by
  refine ⟨Or.inl ⟨t, b, ht, hb, rfl⟩, ?_⟩
  have h2 : (t * b * t) ^ 2 = (b * t) ^ 3 := by
    rw [sq]
    nth_rewrite 1 [hbr]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have e : (t * b * t)⁻¹ * t = (b * t)⁻¹ := by group
  rw [e, inv_pow, inv_pow, h2]

/-- `T = Tw_δ` is the INVERSE twist along `δ` (the handedness of `Rₖ`): the class of
`annulusTwist.symm` along `δ` is a generator, and it is the only such class. -/
theorem torusGenerators_T {S : LabeledSurface.{u} C} {n : ℕ}
    {Ψ : {z : ℂ | ∀ k : Fin n, (1 / 4 : ℝ) < ‖z - ((k : ℕ) + 1 : ℂ)‖} → S}
    {δ β : UnitAddCircle × ℝ → S} {γ : Fin n → UnitAddCircle × ℝ → S}
    {t : ExtendedMappingClassGroup S}
    (ht : S.unlabel.IsChartClass (fun z : (univ : Set (UnitAddCircle × ℝ)) => δ z)
      Homeomorph.annulusTwist.symm t) :
    t ∈ S.torusGenerators Ψ δ β γ ∧ ∀ t', S.unlabel.IsChartClass
      (fun z : (univ : Set (UnitAddCircle × ℝ)) => δ z) Homeomorph.annulusTwist.symm t' → t' = t :=
  ⟨Or.inr (Or.inl ht), fun _ ht' => IsChartClass.unique (fun _ => mem_univ _) ht' ht⟩

/-- Without holes (`M_{1,0}`) the only generators are `S = (T_δ T_β T_δ)⁻¹` and `T = Tw_δ`: there
is no `a_j`, `ωᵢ` or `Rₖ`. -/
theorem torusGenerators_zero {S : LabeledSurface.{u} C}
    (Ψ : {z : ℂ | ∀ k : Fin 0, (1 / 4 : ℝ) < ‖z - ((k : ℕ) + 1 : ℂ)‖} → S)
    (δ β : UnitAddCircle × ℝ → S) (γ : Fin 0 → UnitAddCircle × ℝ → S) :
    S.torusGenerators Ψ δ β γ = {x | (∃ t b, S.unlabel.IsChartClass
      (fun z : (univ : Set (UnitAddCircle × ℝ)) => δ z) Homeomorph.annulusTwist.symm t ∧
      S.unlabel.IsChartClass (fun z : (univ : Set (UnitAddCircle × ℝ)) => β z)
        Homeomorph.annulusTwist.symm b ∧ x = (t * b * t)⁻¹) ∨
      S.unlabel.IsChartClass (fun z : (univ : Set (UnitAddCircle × ℝ)) => δ z)
        Homeomorph.annulusTwist.symm x} := by
  ext x
  constructor
  · rintro (h | h | ⟨j, -⟩ | h)
    · exact Or.inl h
    · exact Or.inr h
    · exact j.elim0
    · rw [sphereGenerators_zero] at h
      exact h.elim
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- In a Lickorish system `a_k` crosses `b_k` once. -/
theorem IsLickorishSystem.crossOnce_a_b {S : LabeledSurface.{u} C} {g : ℕ}
    {c : Fin 4 × Fin g → UnitAddCircle × ℝ → S} (h : S.IsLickorishSystem c) (k : Fin g) :
    S.CrossOnce (c (0, k)) (c (1, k)) :=
  ((h.2.2.2 (0, k) (1, k)).1 ⟨show (0 : Fin 4) ≠ 1 by decide, rfl, Or.inl rfl⟩)

/-- In a Lickorish system `a_{k+1}` crosses `b_k` once. -/
theorem IsLickorishSystem.crossOnce_succ {S : LabeledSurface.{u} C} {g : ℕ}
    {c : Fin 4 × Fin g → UnitAddCircle × ℝ → S} (h : S.IsLickorishSystem c) (k k' : Fin g)
    (hk : (k : ℕ) + 1 = k') : S.CrossOnce (c (0, k')) (c (1, k)) :=
  ((h.2.2.2 (0, k') (1, k)).1 ⟨show (0 : Fin 4) ≠ 1 by decide, rfl, Or.inr ⟨rfl, hk⟩⟩)

/-- `M_{0,1}` (the disc) has no Lickorish generators. -/
theorem lickorishGenerators_zero (S : LabeledSurface.{u} C)
    (c : Fin 4 × Fin 0 → UnitAddCircle × ℝ → S) : S.lickorishGenerators c = ∅ := by
  ext x
  simp only [lickorishGenerators, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨i, -⟩
  exact i.2.elim0

/-- The Lickorish generators are the INVERSE Dehn twists along the curves. -/
theorem mem_lickorishGenerators {S : LabeledSurface.{u} C} {g : ℕ}
    {c : Fin 4 × Fin g → UnitAddCircle × ℝ → S} (x : MappingClassGroup S) :
    x ∈ S.lickorishGenerators c ↔ ∃ i, S.IsChartClass
      (fun z : (univ : Set (UnitAddCircle × ℝ)) => c i z) Homeomorph.annulusTwist.symm x :=
  Iff.rfl

/-- A Lickorish system of genus `g ≥ 1` has at most `4g - 2` generators: each curve has one inverse
twist class, and `a₁ = d₁ = e₁`. -/
theorem IsLickorishSystem.ncard_lickorishGenerators_le {S : LabeledSurface.{u} C} {g : ℕ}
    {c : Fin 4 × Fin g → UnitAddCircle × ℝ → S} (h : S.IsLickorishSystem c) (hg : 1 ≤ g) :
    (S.lickorishGenerators c).ncard ≤ 4 * g - 2 := by
  classical
  let T : Set (Fin 4 × Fin g) := {(2, ⟨0, hg⟩), (3, ⟨0, hg⟩)}ᶜ
  let F : Fin 4 × Fin g → MappingClassGroup S := fun i =>
    if hx : ∃ x, S.IsChartClass (fun z : (univ : Set (UnitAddCircle × ℝ)) => c i z)
      Homeomorph.annulusTwist.symm x then hx.choose else 1
  have hsub : S.lickorishGenerators c ⊆ F '' T := by
    rintro x ⟨i, hi⟩
    obtain ⟨j, hjT, hj⟩ : ∃ j ∈ T, c j = c i := by
      by_cases h2 : i = (2, ⟨0, hg⟩)
      · exact ⟨(0, ⟨0, hg⟩), by simp [T], by rw [h2]; exact (h.2.2.1 ⟨0, hg⟩ rfl).1⟩
      by_cases h3 : i = (3, ⟨0, hg⟩)
      · exact ⟨(0, ⟨0, hg⟩), by simp [T], by rw [h3]; exact (h.2.2.1 ⟨0, hg⟩ rfl).2⟩
      exact ⟨i, by simp [T, h2, h3], rfl⟩
    have hj' : S.IsChartClass (fun z : (univ : Set (UnitAddCircle × ℝ)) => c j z)
        Homeomorph.annulusTwist.symm x := by rw [hj]; exact hi
    have hex : ∃ x, S.IsChartClass (fun z : (univ : Set (UnitAddCircle × ℝ)) => c j z)
        Homeomorph.annulusTwist.symm x := ⟨x, hj'⟩
    refine ⟨j, hjT, ?_⟩
    simp only [F, dif_pos hex]
    exact IsChartClass.unique (fun _ => mem_univ _) hex.choose_spec hj'
  have hT : T.ncard = 4 * g - 2 := by
    show ({(2, ⟨0, hg⟩), (3, ⟨0, hg⟩)}ᶜ : Set (Fin 4 × Fin g)).ncard = 4 * g - 2
    have hne : ((2 : Fin 4), (⟨0, hg⟩ : Fin g)) ≠ (3, ⟨0, hg⟩) := by simp
    have := ncard_add_ncard_compl ({(2, ⟨0, hg⟩), (3, ⟨0, hg⟩)} : Set (Fin 4 × Fin g))
    rw [ncard_pair hne, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin] at this
    omega
  calc (S.lickorishGenerators c).ncard ≤ (F '' T).ncard := ncard_le_ncard hsub (toFinite _)
    _ ≤ T.ncard := ncard_image_le (toFinite _)
    _ = 4 * g - 2 := hT

/-- The empty surface has no standard embedding into any surface. -/
theorem not_isStandardEmbedding_empty {S₂ : LabeledSurface.{u} C} (g n : ℕ)
    (ι : presentationEmptySurface.{u} C → S₂) : ¬ IsStandardEmbedding g n ι := fun h =>
  not_isOfType_empty g 1 h.1

/-- A standard embedding misses the holes of `Σ_{g,n}`. -/
theorem IsStandardEmbedding.not_mem_boundary {S₁ S₂ : LabeledSurface.{u} C} {g n : ℕ}
    {ι : S₁ → S₂} (h : IsStandardEmbedding g n ι) (p : S₁) : ι p ∉ (𝓡∂ 2).boundary S₂ :=
  fun hp => h.2.2.1.le_bot ⟨mem_range_self p, hp⟩

/-- An induced class is represented by an extension commuting with `ι`. -/
theorem IsInducedHom.comm {S₁ S₂ : LabeledSurface.{u} C} {ι : S₁ → S₂}
    {φ : MappingClassGroup S₁ →* ExtendedMappingClassGroup S₂} (h : IsInducedHom ι φ)
    (x : MappingClassGroup S₁) : ∃ f : S₁ ⟶ S₁, toSurf.map f = x.hom ∧
      ∃ f' : S₂.unlabel ⟶ S₂.unlabel, toSurf.map f' = (φ x).hom ∧
        ∀ p, f'.toHomeomorph (ι p) = ι (f.toHomeomorph p) := by
  obtain ⟨f, hf, f', hf', -, h2⟩ := h x
  exact ⟨f, hf, f', hf', fun p => h2 ⟨p, trivial⟩ ⟨f.toHomeomorph p, trivial⟩ rfl⟩

/-- An induced class is represented by a homeomorphism fixing everything off `ι(Σ_{g,1})`. -/
theorem IsInducedHom.fixes {S₁ S₂ : LabeledSurface.{u} C} {ι : S₁ → S₂}
    {φ : MappingClassGroup S₁ →* ExtendedMappingClassGroup S₂} (h : IsInducedHom ι φ)
    (x : MappingClassGroup S₁) : ∃ f' : S₂.unlabel ⟶ S₂.unlabel, toSurf.map f' = (φ x).hom ∧
      ∀ q ∉ closure (range ι), f'.toHomeomorph q = q := by
  obtain ⟨-, -, f', hf', h1, -⟩ := h x
  refine ⟨f', hf', fun q hq => h1 q fun hq' => hq (closure_mono ?_ hq')⟩
  rintro _ ⟨z, rfl⟩
  exact mem_range_self _

/-- The identity embedding induces the inclusion `M'_{g,n} → M_{g,n}`. -/
theorem isInducedHom_id (S : LabeledSurface.{u} C) :
    IsInducedHom (fun p : S => p) (MappingClassGroup.toExtended S) := by
  intro x
  obtain ⟨f, hf⟩ := toSurf.map_surjective x.hom
  obtain ⟨xh, xi, hx1, hx2⟩ := x
  dsimp only at hf
  subst hf
  exact ⟨f, rfl, ⟨Hom.mk f.toHomeomorph f.comp_mem f.mem_boundary (fun _ _ => rfl)
    f.image_points, rfl,
    fun p hp => (hp (subset_closure (mem_range_self (⟨p, trivial⟩ : (univ : Set S))))).elim,
    fun _ _ hz => hz.symm⟩⟩

/-- Classes induced along a standard embedding do not permute the holes. -/
theorem IsInducedHom.proj_eq_one {S₁ S₂ : LabeledSurface.{u} C} {g n : ℕ} {ι : S₁ → S₂}
    {φ : MappingClassGroup S₁ →* ExtendedMappingClassGroup S₂} (hι : IsStandardEmbedding g n ι)
    (h : IsInducedHom ι φ) (x : MappingClassGroup S₁) :
    ExtendedMappingClassGroup.proj S₂ (φ x) = 1 := by
  obtain ⟨-, -, f', hf', h1, -⟩ := h x
  generalize φ x = y at hf'
  obtain ⟨yh, yi, hy1, hy2⟩ := y
  dsimp only at hf'
  subst hf'
  refine Equiv.ext fun p => Subtype.ext ?_
  obtain ⟨_, i, rfl⟩ := p
  have hfix : f'.toHomeomorph (S₂.unlabel.point i) = S₂.unlabel.point i := by
    refine h1 _ fun hp => ?_
    have hp' := closure_mono (s := range fun z : (univ : Set S₁) => ι z) (t := range ι)
      (by rintro _ ⟨z, rfl⟩; exact mem_range_self _) hp
    rw [hι.2.2.2.1.isClosed_range.closure_eq] at hp'
    obtain ⟨q, hq⟩ := hp'
    exact hι.2.2.1.le_bot ⟨⟨q, hq⟩, (S₂.unlabel.point i).2⟩
  exact hfix

/-- Without holes every generator of `M_{g,n}` is an image of `M_{g,1}`: there is no `ωᵢ`, `Rₖ`
or `t_{j,k}`. -/
theorem generalGenerators_zero {S₁ S₂ : LabeledSurface.{u} C} {g : ℕ}
    (φ : MappingClassGroup S₁ →* ExtendedMappingClassGroup S₂)
    (c : Fin 4 × Fin g → UnitAddCircle × ℝ → S₁)
    (Ψ : {z : ℂ | ∀ k : Fin 0, (1 / 4 : ℝ) < ‖z - ((k : ℕ) + 1 : ℂ)‖} → S₂)
    (τ : Fin 0 × Fin g → UnitAddCircle × ℝ → S₂) :
    generalGenerators φ c Ψ τ ⊆ range φ := by
  rintro x (((⟨y, -, rfl⟩ | hx) | ⟨l, d, b, -, -, rfl⟩) | ⟨i, -⟩)
  · exact mem_range_self y
  · rw [sphereGenerators_zero] at hx
    exact hx.elim
  · exact mem_range_self _
  · exact i.1.elim0

/-- `S_l = φ((d_l b_l d_l)⁻¹)` is a generator and, when `d_l`, `b_l` satisfy the braid relation,
`(S_l d_l)³ = S_l²` (so `S_l` is the lift of type `S` for `T = d_l`). -/
theorem generalGenerators_S {S₁ S₂ : LabeledSurface.{u} C} {g n : ℕ}
    (φ : MappingClassGroup S₁ →* ExtendedMappingClassGroup S₂)
    (c : Fin 4 × Fin g → UnitAddCircle × ℝ → S₁)
    (Ψ : {z : ℂ | ∀ k : Fin n, (1 / 4 : ℝ) < ‖z - ((k : ℕ) + 1 : ℂ)‖} → S₂)
    (τ : Fin n × Fin g → UnitAddCircle × ℝ → S₂) (l : Fin g) {d b : MappingClassGroup S₁}
    (hd : S₁.IsChartClass (fun z : (univ : Set (UnitAddCircle × ℝ)) => c (2, l) z)
      Homeomorph.annulusTwist.symm d)
    (hb : S₁.IsChartClass (fun z : (univ : Set (UnitAddCircle × ℝ)) => c (1, l) z)
      Homeomorph.annulusTwist.symm b) (hbr : d * b * d = b * d * b) :
    φ (d * b * d)⁻¹ ∈ generalGenerators φ c Ψ τ ∧
      (φ (d * b * d)⁻¹ * φ d) ^ 3 = (φ (d * b * d)⁻¹) ^ 2 := by
  refine ⟨Or.inl (Or.inr ⟨l, d, b, hd, hb, rfl⟩), ?_⟩
  have h2 : (d * b * d) ^ 2 = (b * d) ^ 3 := by
    rw [sq]
    nth_rewrite 1 [hbr]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have e : (d * b * d)⁻¹ * d = (b * d)⁻¹ := by group
  rw [← map_mul, ← map_pow, ← map_pow, e, inv_pow, inv_pow, h2]

/-- The generating set is not minimal: `S_l` is a generator lying in the subgroup generated by
`φ(d_l)` and `φ(b_l)`, so it is redundant, as the source also notes. -/
theorem generalGenerators_S_mem_closure {S₁ S₂ : LabeledSurface.{u} C} {g n : ℕ}
    (φ : MappingClassGroup S₁ →* ExtendedMappingClassGroup S₂)
    (c : Fin 4 × Fin g → UnitAddCircle × ℝ → S₁)
    (Ψ : {z : ℂ | ∀ k : Fin n, (1 / 4 : ℝ) < ‖z - ((k : ℕ) + 1 : ℂ)‖} → S₂)
    (τ : Fin n × Fin g → UnitAddCircle × ℝ → S₂) (l : Fin g) {d b : MappingClassGroup S₁}
    (hd : S₁.IsChartClass (fun z : (univ : Set (UnitAddCircle × ℝ)) => c (2, l) z)
      Homeomorph.annulusTwist.symm d)
    (hb : S₁.IsChartClass (fun z : (univ : Set (UnitAddCircle × ℝ)) => c (1, l) z)
      Homeomorph.annulusTwist.symm b) :
    φ (d * b * d)⁻¹ ∈ generalGenerators φ c Ψ τ ∧
      φ (d * b * d)⁻¹ ∈ Subgroup.closure ({φ d, φ b} : Set (ExtendedMappingClassGroup S₂)) := by
  refine ⟨Or.inl (Or.inr ⟨l, d, b, hd, hb, rfl⟩), ?_⟩
  have md : φ d ∈ Subgroup.closure ({φ d, φ b} : Set (ExtendedMappingClassGroup S₂)) :=
    Subgroup.subset_closure (mem_insert _ _)
  have mb : φ b ∈ Subgroup.closure ({φ d, φ b} : Set (ExtendedMappingClassGroup S₂)) :=
    Subgroup.subset_closure (mem_insert_of_mem _ rfl)
  rw [map_inv, map_mul, map_mul]
  exact inv_mem (mul_mem (mul_mem md mb) md)

/-- The images of the Lickorish generators are generators of `M_{g,n}`. -/
theorem image_subset_generalGenerators {S₁ S₂ : LabeledSurface.{u} C} {g n : ℕ}
    (φ : MappingClassGroup S₁ →* ExtendedMappingClassGroup S₂)
    (c : Fin 4 × Fin g → UnitAddCircle × ℝ → S₁)
    (Ψ : {z : ℂ | ∀ k : Fin n, (1 / 4 : ℝ) < ‖z - ((k : ℕ) + 1 : ℂ)‖} → S₂)
    (τ : Fin n × Fin g → UnitAddCircle × ℝ → S₂) :
    φ '' S₁.lickorishGenerators c ⊆ generalGenerators φ c Ψ τ := fun _ hx =>
  Or.inl (Or.inl (Or.inl hx))

/-- `t_{j,k}` is the INVERSE twist along `τ (j, k)`: the class of `annulusTwist.symm` along
`τ (j, k)` is a generator, and it is the only such class. -/
theorem generalGenerators_t {S₁ S₂ : LabeledSurface.{u} C} {g n : ℕ}
    (φ : MappingClassGroup S₁ →* ExtendedMappingClassGroup S₂)
    (c : Fin 4 × Fin g → UnitAddCircle × ℝ → S₁)
    (Ψ : {z : ℂ | ∀ k : Fin n, (1 / 4 : ℝ) < ‖z - ((k : ℕ) + 1 : ℂ)‖} → S₂)
    (τ : Fin n × Fin g → UnitAddCircle × ℝ → S₂) (j : Fin n) (k : Fin g)
    {t : ExtendedMappingClassGroup S₂}
    (ht : S₂.unlabel.IsChartClass (fun z : (univ : Set (UnitAddCircle × ℝ)) => τ (j, k) z)
      Homeomorph.annulusTwist.symm t) :
    t ∈ generalGenerators φ c Ψ τ ∧ ∀ t', S₂.unlabel.IsChartClass
      (fun z : (univ : Set (UnitAddCircle × ℝ)) => τ (j, k) z) Homeomorph.annulusTwist.symm t' →
        t' = t :=
  ⟨Or.inr ⟨(j, k), ht⟩, fun _ ht' => IsChartClass.unique (fun _ => mem_univ _) ht' ht⟩

/-- The separation clause at `j = 0`: `τ (0, k)` and `ι(e_k)` separate no two holes. A parallel
copy of `ι(e_k)` satisfies this too; that `τ (0, k)` encloses every hole is the side law, see
`IsHoleCycleSystem.not_joined_zero` and `IsHoleCycleSystem.not_joined_curve`. -/
theorem IsHoleCycleSystem.joined_zero {S₁ S₂ : LabeledSurface.{u} C} {g n : ℕ} {ι : S₁ → S₂}
    {c : Fin 4 × Fin g → UnitAddCircle × ℝ → S₁}
    {e : Fin n ≃ ConnectedComponents ((𝓡∂ 2).boundary S₂)}
    {τ : Fin n × Fin g → UnitAddCircle × ℝ → S₂} (h : IsHoleCycleSystem ι c e τ) (j : Fin n)
    (hj : (j : ℕ) = 0) (k : Fin g) (l l' : Fin n) :
    JoinedIn (τ (j, k) '' univ ×ˢ {1 / 2} ∪ (ι ∘ c (3, k)) '' univ ×ˢ {1 / 2})ᶜ
      (S₂.point (e l)) (S₂.point (e l')) :=
  ((h.2 j k).2.2.1 l l').2 (by simp [Fin.le_def, hj])

/-- `τ (j, k)` and `ι(e_k)` separate the hole `j - 1` (not enclosed) from the hole `j` (enclosed):
the enclosed holes are the source's `X_{j+1}, …, X_n`. -/
theorem IsHoleCycleSystem.not_joined {S₁ S₂ : LabeledSurface.{u} C} {g n : ℕ} {ι : S₁ → S₂}
    {c : Fin 4 × Fin g → UnitAddCircle × ℝ → S₁}
    {e : Fin n ≃ ConnectedComponents ((𝓡∂ 2).boundary S₂)}
    {τ : Fin n × Fin g → UnitAddCircle × ℝ → S₂} (h : IsHoleCycleSystem ι c e τ) (j l : Fin n)
    (hl : (l : ℕ) + 1 = j) (k : Fin g) :
    ¬ JoinedIn (τ (j, k) '' univ ×ˢ {1 / 2} ∪ (ι ∘ c (3, k)) '' univ ×ˢ {1 / 2})ᶜ
      (S₂.point (e l)) (S₂.point (e j)) := fun hJ => by
  have := ((h.2 j k).2.2.1 l j).1 hJ
  simp only [le_refl, iff_true, Fin.le_def] at this
  omega

/-- Side law at `j = 0`: no hole is joined to `ι(e_k) (0, 1)` off the cores of `τ (0, k)` and
`ι(e_k)`; every hole lies in the enclosed region, on the side of `ι(e_k) (0, 0)`. -/
theorem IsHoleCycleSystem.not_joined_zero {S₁ S₂ : LabeledSurface.{u} C} {g n : ℕ}
    {ι : S₁ → S₂} {c : Fin 4 × Fin g → UnitAddCircle × ℝ → S₁}
    {e : Fin n ≃ ConnectedComponents ((𝓡∂ 2).boundary S₂)}
    {τ : Fin n × Fin g → UnitAddCircle × ℝ → S₂} (h : IsHoleCycleSystem ι c e τ) (j : Fin n)
    (hj : (j : ℕ) = 0) (k : Fin g) (l : Fin n) :
    ¬ JoinedIn (τ (j, k) '' univ ×ˢ {1 / 2} ∪ (ι ∘ c (3, k)) '' univ ×ˢ {1 / 2})ᶜ
      (ι (c (3, k) (0, 1))) (S₂.point (e l)) := fun hJ => by
  have := ((h.2 j k).2.2.2.1 l).1.1 hJ
  rw [Fin.lt_def] at this
  omega

/-- Side law: the cycles `τ (j, k)` for distinct hole indices are distinct (hole `min j j'` lies
on different sides of `ι(e_k)` for the two). -/
theorem IsHoleCycleSystem.ne {S₁ S₂ : LabeledSurface.{u} C} {g n : ℕ}
    {ι : S₁ → S₂} {c : Fin 4 × Fin g → UnitAddCircle × ℝ → S₁}
    {e : Fin n ≃ ConnectedComponents ((𝓡∂ 2).boundary S₂)}
    {τ : Fin n × Fin g → UnitAddCircle × ℝ → S₂} (h : IsHoleCycleSystem ι c e τ) {j j' : Fin n}
    (hjj : j ≠ j') (k : Fin g) : τ (j, k) ≠ τ (j', k) := by
  intro heq
  rcases lt_or_gt_of_ne hjj with hlt | hlt
  · have h1 := ((h.2 j k).2.2.2.1 j).1
    have h2 := ((h.2 j' k).2.2.2.1 j).1
    rw [← heq] at h2
    exact lt_irrefl j (h1.1 (h2.2 hlt))
  · have h1 := ((h.2 j k).2.2.2.1 j').1
    have h2 := ((h.2 j' k).2.2.2.1 j').1
    rw [← heq] at h2
    exact lt_irrefl j' (h2.1 (h1.2 hlt))

/-- Side law: no non-exempt curve `ι(c i)` of the system (neither `ι(b_k)` nor an `ι(d_{k'})`,
`ι(e_{k'})` with `k' > k`, which `τ (j, k)` may cross) meets the enclosed region, so an enclosed
hole `l ≥ j` is separated from its core. This excludes a parallel copy of `ι(e_k)` as
`τ (0, k)`. -/
theorem IsHoleCycleSystem.not_joined_curve {S₁ S₂ : LabeledSurface.{u} C} {g n : ℕ}
    {ι : S₁ → S₂} {c : Fin 4 × Fin g → UnitAddCircle × ℝ → S₁}
    {e : Fin n ≃ ConnectedComponents ((𝓡∂ 2).boundary S₂)}
    {τ : Fin n × Fin g → UnitAddCircle × ℝ → S₂} (h : IsHoleCycleSystem ι c e τ) (j l : Fin n)
    (hl : j ≤ l) (k : Fin g) (i : Fin 4 × Fin g) (hi : i ≠ (1, k))
    (hex : ¬ (2 ≤ (i.1 : ℕ) ∧ k < i.2)) (hc : c i ≠ c (3, k))
    (x : S₂) (hx : x ∈ (ι ∘ c i) '' univ ×ˢ {1 / 2}) :
    ¬ JoinedIn (τ (j, k) '' univ ×ˢ {1 / 2} ∪ (ι ∘ c (3, k)) '' univ ×ˢ {1 / 2})ᶜ
      (S₂.point (e l)) x := fun hJ =>
  absurd (((h.2 j k).2.2.2.1 l).1.1 (((h.2 j k).2.2.2.2 i hi hex hc x hx).trans hJ.symm))
    (not_lt.2 hl)

/-- Exemption: the laws admit cycles meeting `ι(d_{k'})`, `ι(e_{k'})` for `k' > k`, as the source's
`t_{j,k}` must (it leaves the chain neighbourhood `N_{k'}` through `d_{k'} ∪ e_{k'}` on its way to
the holes). Positive annuli with the crossing, separation and side laws that miss every `ι(a_i)`,
every `ι(b_i)` other than `ι(b_k)` and every `ι(d_{k'})`, `ι(e_{k'})` with `k' ≤ k`, and whose
enclosed region meets none of those curves, form a hole-cycle system whatever they do to the
exempt curves. This fails under the stricter clause that would also forbid meeting the exempt
curves. -/
theorem IsHoleCycleSystem.of_disjoint {S₁ S₂ : LabeledSurface.{u} C} {g n : ℕ}
    {ι : S₁ → S₂} {c : Fin 4 × Fin g → UnitAddCircle × ℝ → S₁}
    {e : Fin n ≃ ConnectedComponents ((𝓡∂ 2).boundary S₂)}
    {τ : Fin n × Fin g → UnitAddCircle × ℝ → S₂}
    (hpos : ∀ i, S₂.IsPositiveChart
      ⟨fun p => ((((p.2 : ℝ) / 2 : ℝ) : UnitAddCircle), (p.1 : ℝ)), by fun_prop⟩
      (fun z : (univ : Set (UnitAddCircle × ℝ)) => τ i z))
    (hcross : ∀ j k, S₂.CrossOnce (τ (j, k)) (ι ∘ c (1, k)))
    (hdisj : ∀ j k (i : Fin 4 × Fin g), i ≠ (1, k) → ((i.1 : ℕ) ≤ 1 ∨ i.2 ≤ k) →
      Disjoint (range (τ (j, k))) (range (ι ∘ c i)))
    (hsep : ∀ j k (l l' : Fin n),
      JoinedIn (τ (j, k) '' univ ×ˢ {1 / 2} ∪ (ι ∘ c (3, k)) '' univ ×ˢ {1 / 2})ᶜ
        (S₂.point (e l)) (S₂.point (e l')) ↔ (j ≤ l ↔ j ≤ l'))
    (hside : ∀ j k (l : Fin n),
      (JoinedIn (τ (j, k) '' univ ×ˢ {1 / 2} ∪ (ι ∘ c (3, k)) '' univ ×ˢ {1 / 2})ᶜ
        (ι (c (3, k) (0, 1))) (S₂.point (e l)) ↔ l < j) ∧
      (JoinedIn (τ (j, k) '' univ ×ˢ {1 / 2} ∪ (ι ∘ c (3, k)) '' univ ×ˢ {1 / 2})ᶜ
        (ι (c (3, k) (0, 0))) (S₂.point (e l)) ↔ j ≤ l))
    (hcurve : ∀ j k (i : Fin 4 × Fin g), i ≠ (1, k) → ((i.1 : ℕ) ≤ 1 ∨ i.2 ≤ k) →
      c i ≠ c (3, k) → ∀ x ∈ (ι ∘ c i) '' univ ×ˢ {1 / 2},
        JoinedIn (τ (j, k) '' univ ×ˢ {1 / 2} ∪ (ι ∘ c (3, k)) '' univ ×ˢ {1 / 2})ᶜ
          (ι (c (3, k) (0, 1))) x) :
    IsHoleCycleSystem ι c e τ :=
  ⟨hpos, fun j k => ⟨hcross j k,
    fun i hi hex => hdisj j k i hi (by rw [not_and_or, not_le, not_lt] at hex; omega),
    hsep j k, hside j k,
    fun i hi hex => hcurve j k i hi (by rw [not_and_or, not_le, not_lt] at hex; omega)⟩⟩

/-- Side law: `τ (j, k) ∪ ι(e_k)` separates the two sides `ι(e_k) (0, 1)` and `ι(e_k) (0, 0)` of
`ι(e_k)`'s core (`n ≥ 1`: the last hole is enclosed). -/
theorem IsHoleCycleSystem.not_joined_sides {S₁ S₂ : LabeledSurface.{u} C} {g n : ℕ}
    {ι : S₁ → S₂} {c : Fin 4 × Fin g → UnitAddCircle × ℝ → S₁}
    {e : Fin n ≃ ConnectedComponents ((𝓡∂ 2).boundary S₂)}
    {τ : Fin n × Fin g → UnitAddCircle × ℝ → S₂} (h : IsHoleCycleSystem ι c e τ) (j : Fin n)
    (k : Fin g) :
    ¬ JoinedIn (τ (j, k) '' univ ×ˢ {1 / 2} ∪ (ι ∘ c (3, k)) '' univ ×ˢ {1 / 2})ᶜ
      (ι (c (3, k) (0, 1))) (ι (c (3, k) (0, 0))) := fun hJ =>
  absurd (((h.2 j k).2.2.2.1 j).1.1 (hJ.trans (((h.2 j k).2.2.2.1 j).2.2 le_rfl)))
    (lt_irrefl j)

end LabeledSurface

namespace Homeomorph

/-- The spin fixes its centre. -/
theorem spin_center (c : ℂ) (a r₀ r₁ : ℝ) : spin c a r₀ r₁ c = c := by
  show c + Complex.exp _ * (c - c) = c
  simp

/-- The spin preserves the distance to its centre. -/
theorem norm_spin_sub (c z : ℂ) (a r₀ r₁ : ℝ) : ‖spin c a r₀ r₁ z - c‖ = ‖z - c‖ := by
  show ‖c + Complex.exp (((a * max 0 (min ((r₁ - ‖z - c‖) / (r₁ - r₀)) 1) : ℝ) : ℂ)
    * Complex.I) * (z - c) - c‖ = ‖z - c‖
  rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- A spin through `π/2` turns `1` (inside the ring) counterclockwise to `i`. -/
theorem spin_quarter : spin 0 (Real.pi / 2) 1 2 1 = Complex.I := by
  show (0 : ℂ) +
    Complex.exp (((Real.pi / 2 * max 0 (min ((2 - ‖(1 : ℂ) - 0‖) / (2 - 1)) 1) : ℝ) : ℂ) *
      Complex.I) * (1 - 0) = Complex.I
  have h : Real.pi / 2 * max 0 (min ((2 - ‖(1 : ℂ) - 0‖) / (2 - 1)) 1) = Real.pi / 2 := by
    norm_num
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

/-- The model of `R₁` turns the point at radius `11/32` a quarter counterclockwise: it is the
inverse (right-handed) twist of the ring `1/4 ≤ r ≤ 3/8`, not the positive one. -/
theorem holeTwist_zero_quarter :
    holeTwist 0 (1 + 11 / 32) = 1 + 11 / 32 * Complex.I := by
  show ((0 : ℕ) + 1 : ℂ) + Complex.exp (((2 * Real.pi * max 0 (min ((3 / 8 -
    ‖(1 + 11 / 32 : ℂ) - ((0 : ℕ) + 1 : ℂ)‖) / (3 / 8 - 1 / 4)) 1) : ℝ) : ℂ) * Complex.I) *
    ((1 + 11 / 32 : ℂ) - ((0 : ℕ) + 1 : ℂ)) = 1 + 11 / 32 * Complex.I
  have hn : ‖(1 + 11 / 32 : ℂ) - ((0 : ℕ) + 1 : ℂ)‖ = 11 / 32 := by
    rw [show (1 + 11 / 32 : ℂ) - ((0 : ℕ) + 1 : ℂ) = ((11 / 32 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have h : 2 * Real.pi * max 0 (min ((3 / 8 - ‖(1 + 11 / 32 : ℂ) - ((0 : ℕ) + 1 : ℂ)‖) /
      (3 / 8 - 1 / 4)) 1) = Real.pi / 2 := by
    rw [hn]; norm_num; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  push_cast
  ring

/-- Evaluating a spin once its angle at `z` is known. -/
theorem spin_apply_eq (c z : ℂ) (a r₀ r₁ θ : ℝ)
    (h : a * max 0 (min ((r₁ - ‖z - c‖) / (r₁ - r₀)) 1) = θ) :
    spin c a r₀ r₁ z = c + Complex.exp (θ * Complex.I) * (z - c) := by
  show c + Complex.exp (((a * max 0 (min ((r₁ - ‖z - c‖) / (r₁ - r₀)) 1) : ℝ) : ℂ)
    * Complex.I) * (z - c) = _
  rw [h]

/-- The model of `R₁` is the identity outside its ring. -/
theorem holeTwist_zero_far : holeTwist 0 0 = 0 := by
  show ((0 : ℕ) + 1 : ℂ) + Complex.exp (((2 * Real.pi * max 0 (min ((3 / 8 -
    ‖(0 : ℂ) - ((0 : ℕ) + 1 : ℂ)‖) / (3 / 8 - 1 / 4)) 1) : ℝ) : ℂ) * Complex.I) *
    ((0 : ℂ) - ((0 : ℕ) + 1 : ℂ)) = 0
  have h : 2 * Real.pi * max 0 (min ((3 / 8 - ‖(0 : ℂ) - ((0 : ℕ) + 1 : ℂ)‖) /
      (3 / 8 - 1 / 4)) 1) = 0 := by
    norm_num
  rw [h]
  simp

/-- The model of `ω₁` is the identity far from the holes `1, 2` (at `-10`). -/
theorem holeBraiding_zero_far : holeBraiding 0 (-10) = -10 := by
  have far : ∀ (c : ℂ) (a r₀ r₁ : ℝ), r₁ - ‖(-10 : ℂ) - c‖ ≤ 0 → r₀ < r₁ →
      spin c a r₀ r₁ (-10) = -10 := fun c a r₀ r₁ h h01 => by
    show c + Complex.exp (((a * max 0 (min ((r₁ - ‖(-10 : ℂ) - c‖) / (r₁ - r₀)) 1) : ℝ) : ℂ)
      * Complex.I) * ((-10 : ℂ) - c) = -10
    rw [max_eq_left (min_le_of_left_le (div_nonpos_of_nonpos_of_nonneg h (by linarith)))]
    simp
  have n1 : ∀ r : ℝ, r ≤ 8 → ∀ c : ℂ, ‖c‖ ≤ 2 → r - ‖(-10 : ℂ) - c‖ ≤ 0 := fun r hr c hc => by
    have : (10 : ℝ) - ‖c‖ ≤ ‖(-10 : ℂ) - c‖ := by
      have := norm_sub_norm_le (-10 : ℂ) c
      rw [norm_neg, Complex.norm_ofNat] at this
      linarith
    linarith
  simp only [holeBraiding, Homeomorph.trans_apply, Nat.cast_zero, zero_add]
  rw [far 1 _ _ _ (n1 _ (by norm_num) _ (by simp)) (by norm_num),
    far 2 _ _ _ (n1 _ (by norm_num) _ (by simp)) (by norm_num),
    far (3 / 2) _ _ _ (n1 _ (by norm_num) _ (by norm_num [Complex.norm_div])) (by norm_num)]

/-- Halfway through its relaxation ring the model of `ω₁` has turned the point `3/2 + 7/8`
counterclockwise by `π/2` (the spins about the holes `1`, `2` are the identity there). -/
theorem holeBraiding_zero_ring :
    holeBraiding 0 (3 / 2 + 7 / 8) = 3 / 2 + 7 / 8 * Complex.I := by
  have id' : ∀ (c z : ℂ) (a r₀ r₁ : ℝ), r₁ - ‖z - c‖ ≤ 0 → r₀ < r₁ → spin c a r₀ r₁ z = z :=
    fun c z a r₀ r₁ h h01 => by
      rw [spin_apply_eq c z a r₀ r₁ 0 (by
        rw [max_eq_left (min_le_of_left_le (div_nonpos_of_nonpos_of_nonneg h (by linarith))),
          mul_zero])]
      simp
  have e1 : ‖(3 / 2 + 7 / 8 : ℂ) - 1‖ = 11 / 8 := by
    rw [show (3 / 2 + 7 / 8 : ℂ) - 1 = ((11 / 8 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have e2 : ‖(3 / 2 + 7 / 8 : ℂ) - 2‖ = 3 / 8 := by
    rw [show (3 / 2 + 7 / 8 : ℂ) - 2 = ((3 / 8 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have e3 : ‖(3 / 2 + 7 / 8 : ℂ) - 3 / 2‖ = 7 / 8 := by
    rw [show (3 / 2 + 7 / 8 : ℂ) - 3 / 2 = ((7 / 8 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  simp only [holeBraiding, Homeomorph.trans_apply, Nat.cast_zero, zero_add]
  rw [id' 1 _ _ _ _ (by rw [e1]; norm_num) (by norm_num),
    id' 2 _ _ _ _ (by rw [e2]; norm_num) (by norm_num),
    spin_apply_eq _ _ _ _ _ (Real.pi / 2) (by rw [e3]; norm_num; ring),
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  push_cast
  ring

/-- The model of `ω₁` carries the centre `1` of hole `1` to the centre `2` of hole `2`. -/
theorem holeBraiding_zero_one : holeBraiding 0 1 = 2 := by
  simp only [holeBraiding, Homeomorph.trans_apply, Nat.cast_zero, zero_add]
  have e2 : ‖(1 : ℂ) - 2‖ = 1 := by
    rw [show (1 : ℂ) - 2 = ((-1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
    norm_num
  have e3 : ‖(1 : ℂ) - 3 / 2‖ = 1 / 2 := by
    rw [show (1 : ℂ) - 3 / 2 = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
    norm_num [abs_of_neg]
  have h2 : spin 2 (-Real.pi) (1 / 4) (3 / 8) 1 = 1 := by
    rw [spin_apply_eq 2 1 _ _ _ 0 (by rw [e2]; norm_num)]
    simp
  rw [spin_center, h2, spin_apply_eq (3 / 2) 1 _ _ _ Real.pi (by rw [e3]; norm_num),
    Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi, Real.sin_pi]
  push_cast
  ring

/-- The model of `ω₁` carries the model chosen point `1 - 1/4` of hole `1` to the model chosen
point `2 - 1/4` of hole `2`. -/
theorem holeBraiding_zero_point : holeBraiding 0 (1 - 1 / 4) = 2 - 1 / 4 := by
  simp only [holeBraiding, Homeomorph.trans_apply, Nat.cast_zero, zero_add]
  have e1 : ‖(1 - 1 / 4 : ℂ) - 1‖ = 1 / 4 := by
    rw [show (1 - 1 / 4 : ℂ) - 1 = ((-1 / 4 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
    norm_num [abs_of_neg]
  rw [spin_apply_eq 1 _ _ _ _ (-Real.pi) (by rw [e1]; norm_num), Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi,
    Real.sin_pi]
  have hv : (1 : ℂ) + (((-1 : ℝ) : ℂ) + ((-(0 : ℝ) : ℝ) : ℂ) * Complex.I) * (1 - 1 / 4 - 1) =
      5 / 4 := by push_cast; ring
  rw [hv]
  have e2 : ‖(5 / 4 : ℂ) - 2‖ = 3 / 4 := by
    rw [show (5 / 4 : ℂ) - 2 = ((-3 / 4 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
    norm_num [abs_of_neg]
  have e3 : ‖(5 / 4 : ℂ) - 3 / 2‖ = 1 / 4 := by
    rw [show (5 / 4 : ℂ) - 3 / 2 = ((-1 / 4 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
    norm_num [abs_of_neg]
  have h2 : spin 2 (-Real.pi) (1 / 4) (3 / 8) (5 / 4) = 5 / 4 := by
    rw [spin_apply_eq 2 _ _ _ _ 0 (by rw [e2]; norm_num)]
    simp
  rw [h2, spin_apply_eq (3 / 2) _ _ _ _ Real.pi (by rw [e3]; norm_num), Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi, Real.sin_pi]
  push_cast
  ring

end Homeomorph

namespace CategoryTheory

namespace DualCowedge

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

/-- Maps into a left dual are determined by their evaluations. -/
theorem leftDual_hom_ext {W Z : C} {g h : W ⟶ (ᘁZ)}
    (H : Z ◁ g ≫ ε_ (ᘁZ) Z = Z ◁ h ≫ ε_ (ᘁZ) Z) : g = h := by
  have := congrArg (tensorLeftHomEquiv W (ᘁZ) Z (𝟙_ C)) H
  rw [tensorLeftHomEquiv_whiskerLeft_comp_evaluation,
    tensorLeftHomEquiv_whiskerLeft_comp_evaluation] at this
  simpa using this

/-- `(A ⊗ Y)∨ ≅ Y∨ ⊗ A∨` is natural in `Y`. -/
theorem leftDualTensorIso_inv_naturality (A : C) {Y' Y : C} (f : Y' ⟶ Y) :
    leftAdjointMate f ▷ (ᘁA) ≫ (leftDualTensorIso A Y').inv =
      (leftDualTensorIso A Y).inv ≫ leftAdjointMate (A ◁ f) := by
  have ev : ∀ Y : C, (A ⊗ Y) ◁ (leftDualTensorIso A Y).inv ≫ ε_ (ᘁ(A ⊗ Y)) (A ⊗ Y) =
      ε_ ((ᘁY) ⊗ (ᘁA)) (A ⊗ Y) := fun Y => by
    have := @leftAdjointMate_comp_evaluation C _ _ (A ⊗ Y) (A ⊗ Y) ⟨ᘁ(A ⊗ Y)⟩
      ⟨(ᘁY) ⊗ (ᘁA)⟩ (𝟙 _)
    rw [id_whiskerRight, Category.id_comp] at this
    exact this
  apply leftDual_hom_ext
  rw [whiskerLeft_comp, Category.assoc, ev, whiskerLeft_comp, Category.assoc,
    leftAdjointMate_comp_evaluation, whisker_exchange_assoc, ev]
  calc (A ⊗ Y') ◁ leftAdjointMate f ▷ (ᘁA) ≫ ε_ ((ᘁY') ⊗ (ᘁA)) (A ⊗ Y')
      = 𝟙 _ ⊗≫ A ◁ ((Y' ◁ leftAdjointMate f ≫ ε_ (ᘁY') Y') ▷ (ᘁA)) ⊗≫ ε_ (ᘁA) A := by
        rw [ExactPairing.tensor_evaluation]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ ((f ▷ (ᘁY) ≫ ε_ (ᘁY) Y) ▷ (ᘁA)) ⊗≫ ε_ (ᘁA) A := by
        rw [leftAdjointMate_comp_evaluation]
    _ = (A ◁ f) ▷ ((ᘁY) ⊗ (ᘁA)) ≫ ε_ ((ᘁY) ⊗ (ᘁA)) (A ⊗ Y) := by
        rw [ExactPairing.tensor_evaluation]; monoidal

/-- Transposing `(A ⊗ W) ⊗ ᘁA → F` to `W → ᘁA ⊗ (F ⊗ A)`. -/
def conjugationEquiv (A F W : C) : ((A ⊗ W) ⊗ (ᘁA) ⟶ F) ≃ (W ⟶ (ᘁA) ⊗ (F ⊗ A)) :=
  (tensorRightHomEquiv (A ⊗ W) (ᘁA) A F).trans (tensorLeftHomEquiv W (ᘁA) A (F ⊗ A))

theorem conjugationEquiv_symm_comp (A F : C) {W' W : C} (g : W' ⟶ W) (h : W ⟶ (ᘁA) ⊗ (F ⊗ A)) :
    (conjugationEquiv A F W').symm (g ≫ h) = (A ◁ g) ▷ (ᘁA) ≫ (conjugationEquiv A F W).symm h := by
  simp only [conjugationEquiv, Equiv.symm_trans_apply, tensorLeftHomEquiv_symm_naturality,
    tensorRightHomEquiv_symm_naturality]

theorem conjugationEquiv_comp (A F : C) {W' W : C} (g : W' ⟶ W) (k : (A ⊗ W) ⊗ (ᘁA) ⟶ F) :
    conjugationEquiv A F W' ((A ◁ g) ▷ (ᘁA) ≫ k) = g ≫ conjugationEquiv A F W k := by
  rw [← Equiv.eq_symm_apply, conjugationEquiv_symm_comp, Equiv.symm_apply_apply]

/-- On a universal cowedge a coend conjugation exists. -/
theorem exists_isConjugation {c : Cowedge (leftDualBifunctor C)} (hc : IsColimit c) (X : C) :
    ∃ Φ, IsConjugation c X Φ := by
  let A := ᘁX
  let leg : ∀ N : C, N ⊗ (ᘁN) ⟶ c.pt := fun N => c.π N
  let r : ∀ N : C, (A ⊗ (N ⊗ (ᘁN))) ⊗ (ᘁA) ⟶ c.pt := fun N =>
    ((α_ _ _ _).inv ▷ _ ≫ (α_ _ _ _).hom ≫ (A ⊗ N) ◁ (leftDualTensorIso A N).inv) ≫
      leg (A ⊗ N)
  have rdinat : ∀ ⦃i j : C⦄ (f : i ⟶ j), (A ◁ (i ◁ leftAdjointMate f)) ▷ (ᘁA) ≫ r i =
      (A ◁ (f ▷ (ᘁj))) ▷ (ᘁA) ≫ r j := fun i j f => by
    have cond : (A ⊗ i) ◁ leftAdjointMate (A ◁ f) ≫ leg (A ⊗ i) =
        (A ◁ f) ▷ (ᘁ(A ⊗ j)) ≫ leg (A ⊗ j) := Cowedge.condition c (A ◁ f)
    calc (A ◁ (i ◁ leftAdjointMate f)) ▷ (ᘁA) ≫ r i
        = 𝟙 _ ⊗≫ (A ⊗ i) ◁ (leftAdjointMate f ▷ (ᘁA) ≫ (leftDualTensorIso A i).inv) ≫
            leg (A ⊗ i) := by simp only [r]; monoidal
      _ = 𝟙 _ ⊗≫ (A ⊗ i) ◁ (leftDualTensorIso A j).inv ≫
            ((A ⊗ i) ◁ leftAdjointMate (A ◁ f) ≫ leg (A ⊗ i)) := by
          rw [leftDualTensorIso_inv_naturality, whiskerLeft_comp, Category.assoc]
      _ = 𝟙 _ ⊗≫ (A ◁ f) ▷ _ ≫ (A ⊗ j) ◁ (leftDualTensorIso A j).inv ≫ leg (A ⊗ j) := by
          rw [cond, whisker_exchange_assoc]
      _ = (A ◁ (f ▷ (ᘁj))) ▷ (ᘁA) ≫ r j := by simp only [r]; monoidal
  let Ψ := Cowedge.IsColimit.desc hc (fun N => conjugationEquiv A c.pt (N ⊗ (ᘁN)) (r N))
    (fun i j f => by
    show i ◁ leftAdjointMate f ≫ conjugationEquiv A c.pt (i ⊗ (ᘁi)) (r i) =
      f ▷ (ᘁj) ≫ conjugationEquiv A c.pt (j ⊗ (ᘁj)) (r j)
    rw [← conjugationEquiv_comp, ← conjugationEquiv_comp, rdinat])
  refine ⟨(conjugationEquiv A c.pt c.pt).symm Ψ, fun N => ?_⟩
  rw [← conjugationEquiv_symm_comp]
  erw [Cowedge.IsColimit.π_desc]
  exact Equiv.symm_apply_apply _ _

/-- On a universal cowedge the coend conjugation is unique. -/
theorem IsConjugation.unique {c : Cowedge (leftDualBifunctor C)} (hc : IsColimit c) {X : C}
    {Φ Φ' : ((ᘁX) ⊗ c.pt) ⊗ (ᘁ(ᘁX)) ⟶ c.pt} (h : IsConjugation c X Φ)
    (h' : IsConjugation c X Φ') : Φ = Φ' := by
  apply (conjugationEquiv (ᘁX) c.pt c.pt).injective
  apply Cowedge.IsColimit.hom_ext hc
  intro (N : C)
  show (c.π N : N ⊗ (ᘁN) ⟶ c.pt) ≫ _ = (c.π N : N ⊗ (ᘁN) ⟶ c.pt) ≫ _
  rw [← conjugationEquiv_comp, ← conjugationEquiv_comp, h N, h' N]

end DualCowedge

end CategoryTheory

namespace LabeledSurface

open scoped Manifold

variable {C : Type v}

/-- The empty chart of the plane into the empty surface is a positive chart for the hole-chart
disc: `IsPositiveChart` is not the constant `False` (the constant `True` is ruled out by
`not_isPositiveChart_of_not_injective`).
Catalogue: qt-con-mapping-class-group-of-a-sphere-with-n-marked-points-holes. -/
theorem isPositiveChart_empty :
    (presentationEmptySurface.{u} C).IsPositiveChart (U := (∅ : Set ℂ))
      ⟨fun p => ((p.1 : ℝ) + (p.2 : ℝ) * Complex.I) / 8, by fun_prop⟩
      (fun z => (Set.notMem_empty _ z.2).elim) :=
  ⟨IsOpenEmbedding.of_isEmpty _, fun φ _ => (Set.notMem_empty _ (φ (0, 0)).2).elim⟩

/-- A map that is not injective is no positive chart: `IsPositiveChart` is not the constant
`True`. Catalogue: qt-con-mapping-class-group-of-a-sphere-with-n-marked-points-holes. -/
theorem not_isPositiveChart_of_not_injective {S : LabeledSurface.{u} C} {X : Type*}
    [TopologicalSpace X] {U : Set X} (d : C(I × I, X)) {Ψ : U → S}
    (hΨ : ¬ Function.Injective Ψ) : ¬ S.IsPositiveChart d Ψ :=
  fun ⟨h, _⟩ => hΨ h.injective

/-- A map of the plane with holes that is not injective is no hole chart: `IsHoleChart` is not
the constant `True` (hypothesis on the input map).
Catalogue: qt-con-mapping-class-group-of-a-sphere-with-n-marked-points-holes. -/
theorem no_chart {S : LabeledSurface.{u} C} {n : ℕ}
    (e : Fin n ≃ ConnectedComponents ((𝓡∂ 2).boundary S))
    {Ψ : {z : ℂ | ∀ k : Fin n, (1 / 4 : ℝ) < ‖z - ((k : ℕ) + 1 : ℂ)‖} → S}
    (hΨ : ¬ Function.Injective Ψ) : ¬ S.IsHoleChart e Ψ :=
  fun h => hΨ h.1.1.injective

/-- Annuli with disjoint images do not cross once: `CrossOnce` is not the constant `True`
(hypothesis on the input annuli).
Catalogue: qt-con-mapping-class-group-of-a-torus-with-n-marked-points-holes. -/
theorem not_crossOnce {S : LabeledSurface.{u} C} {ψ₁ ψ₂ : UnitAddCircle × ℝ → S}
    (hd : Disjoint (range ψ₁) (range ψ₂)) : ¬ S.CrossOnce ψ₁ ψ₂ := by
  rintro ⟨φ, -, h₁, h₂, -⟩
  let p : I × I := (⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩)
  obtain ⟨a, -, ha⟩ := h₁ p rfl
  obtain ⟨b, -, hb⟩ := h₂ p rfl
  exact hd.ne_of_mem (mem_range_self a) (mem_range_self b) (ha.trans hb.symm)

/-- A surface of type `Σ_{g,n}` with `g ≠ 1` carries no torus frame: `IsTorusFrame` is not the
constant `True` (hypothesis on the genus of the input surface).
Catalogue: qt-con-mapping-class-group-of-a-torus-with-n-marked-points-holes. -/
theorem no_frame {S : LabeledSurface.{u} C} {g n : ℕ} (hg : g ≠ 1)
    (hS : S.IsOfType g n) (e : Fin n ≃ ConnectedComponents ((𝓡∂ 2).boundary S))
    (Ψ : {z : ℂ | ∀ k : Fin n, (1 / 4 : ℝ) < ‖z - ((k : ℕ) + 1 : ℂ)‖} → S)
    (δ β : UnitAddCircle × ℝ → S) (γ : Fin n → UnitAddCircle × ℝ → S) :
    ¬ S.IsTorusFrame e Ψ δ β γ :=
  fun h => hg (hS.unique h.1).1

/-- The empty curve system of genus `0` on the empty surface is no Lickorish system (the empty
surface is not a `Σ_{0,1}`): `IsLickorishSystem` is not the constant `True`.
Catalogue: qt-con-humphries-lickorish-generators-of-the-mapping-class-group-of. -/
theorem not_isLickorishSystem_empty :
    ¬ (presentationEmptySurface.{u} C).IsLickorishSystem (g := 0) (fun i => i.2.elim0) :=
  fun h => not_isOfType_empty 0 1 h.1

/-- The (empty) labelling of the holes of the empty surface by `Fin 0`. -/
def presentationEmptyHoles :
    Fin 0 ≃ ConnectedComponents ((𝓡∂ 2).boundary (presentationEmptySurface.{u} C)) where
  toFun i := i.elim0
  invFun x := PEmpty.elim (ConnectedComponents.surjective_coe x).choose.1
  left_inv i := i.elim0
  right_inv x := PEmpty.elim (ConnectedComponents.surjective_coe x).choose.1

/-- The empty cycle system (`g = n = 0`) along the identity of the empty surface is a hole cycle
system: `IsHoleCycleSystem` is not the constant `False` (the constant `True` is ruled out by
`not_isHoleCycleSystem_of_disjoint`).
Catalogue: qt-con-generators-of-mg-n-images-of-ak-bk-dk-ek-braidings-twists-sl. -/
theorem isHoleCycleSystem_empty :
    IsHoleCycleSystem (S₁ := presentationEmptySurface.{u} C)
      (S₂ := presentationEmptySurface.{u} C) (g := 0) (n := 0) id (fun i => i.2.elim0)
      presentationEmptyHoles (fun i => i.1.elim0) :=
  ⟨fun i => i.1.elim0, fun j => j.elim0⟩

/-- A cycle `τ (j, k)` disjoint from `ι(b_k)` (it cannot cross it once) spoils a hole cycle
system: `IsHoleCycleSystem` is not the constant `True` (hypothesis on the input curves).
Catalogue: qt-con-generators-of-mg-n-images-of-ak-bk-dk-ek-braidings-twists-sl. -/
theorem not_isHoleCycleSystem_of_disjoint {S₁ S₂ : LabeledSurface.{u} C} {g n : ℕ}
    {ι : S₁ → S₂} {c : Fin 4 × Fin g → UnitAddCircle × ℝ → S₁}
    (e : Fin n ≃ ConnectedComponents ((𝓡∂ 2).boundary S₂))
    {τ : Fin n × Fin g → UnitAddCircle × ℝ → S₂} (j : Fin n) (k : Fin g)
    (hd : Disjoint (range (τ (j, k))) (range (ι ∘ c (1, k)))) :
    ¬ IsHoleCycleSystem ι c e τ :=
  fun h => not_crossOnce hd (h.2 j k).1

end LabeledSurface
