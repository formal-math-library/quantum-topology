import Canon.Other.Proofs.Lemmas.Topology.CocycleHom
import Canon.Other.Proofs.Lemmas.TQFT.StandardCollar
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Generators

/-!
# The standard surface and handlebody over the punctured plane

The standard surface and the open standard handlebody project to the plane without the centres of
the holes. Homomorphisms from the fundamental group of the punctured plane can be prescribed on
the images of the loops around the holes, the images of the loops across the holes being trivial,
and the collar followed by the projection is homotopic to the projection of the surface.
-/

noncomputable section

open Set Filter
open scoped Topology unitInterval Manifold
open Path.Homotopic.Quotient (mk)
open Path.Homotopic (Quotient)
open Canon.CharacterVariety.HandlebodyDensity

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g : ℕ}

/-- The plane without the centres of the holes. -/
abbrev PuncturedPlane (g : ℕ) : Type :=
  {w : ℝ × ℝ // ∀ i : Fin g, w ≠ (3 * (((i : ℕ) : ℝ) + 1), 0)}

/-- Planar region points are not centres. -/
theorem InRegion.ne_centre {w : ℝ × ℝ} (h : InRegion g w) (i : Fin g) :
    w ≠ (3 * (((i : ℕ) : ℝ) + 1), 0) := by
  rintro rfl
  have := h (some i)
  simp [factor] at this
  linarith

variable (g) in
/-- The projection of the surface. -/
def planeMap : C(Surface g, PuncturedPlane g) :=
  ⟨fun p => ⟨plane p, (inRegion_plane p).ne_centre⟩, continuous_plane.subtype_mk _⟩

variable (g) in
/-- The projection of the handlebody. -/
def handlebodyPlane : C(standardHandlebodyUnion [g], PuncturedPlane g) :=
  ⟨fun p => ⟨(p.1 0, p.1 1), fun i => InRegion.ne_centre (fun k => by
      have h := (profile_pos_iff.1 (mem_handlebody.1 p.2).1 k).le
      cases k <;> simpa [factor] using h) i⟩,
    Continuous.subtype_mk (by fun_prop) _⟩

/-- The punctured plane slit along the vertical rays from the centres on the side away from
`ε`. -/
abbrev SlitPlane (g : ℕ) (ε : ℝ) : Type :=
  {w : PuncturedPlane g // ∀ i : Fin g, w.1.1 = 3 * (((i : ℕ) : ℝ) + 1) → 0 < ε * w.1.2}

/-- The planar slit domains are simply connected. -/
theorem loop_homotopic_refl (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    {a : SlitPlane g ε} (l : Path a a) : l.Homotopic (Path.refl a) := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hne : ∀ w : ℝ × ℝ, (∀ i : Fin g, w.1 = 3 * (((i : ℕ) : ℝ) + 1) → 0 < ε * w.2) →
      ∀ i : Fin g, w ≠ (3 * (((i : ℕ) : ℝ) + 1), 0) := fun w hw i e => by
    simpa [e] using hw i (by rw [e])
  let f : C(SlitPlane g ε, SlitPlane g ε) := ⟨fun w => ⟨⟨(w.1.1.1, ε * (|ε * w.1.1.2| + 1)),
      hne _ fun i _ => by rw [← mul_assoc, hε2, one_mul]; positivity⟩,
    fun i _ => by rw [← mul_assoc, hε2, one_mul]; positivity⟩, by fun_prop⟩
  let H₁ : C(I × SlitPlane g ε, SlitPlane g ε) := ⟨fun z => ⟨⟨(z.2.1.1.1,
      (1 - (z.1 : ℝ)) * z.2.1.1.2 + z.1 * (ε * (|ε * z.2.1.1.2| + 1))), hne _ fun i h => by
        have h1 := z.2.2 i h
        rw [mul_add, mul_left_comm ε (z.1 : ℝ), ← mul_assoc ε ε, hε2, one_mul, mul_left_comm ε]
        rcases z.1.2.1.lt_or_eq with h0 | h0
        · have h2 : 0 ≤ (1 - (z.1 : ℝ)) * (ε * z.2.1.1.2) :=
            mul_nonneg (by linarith [z.1.2.2]) h1.le
          have h3 : 0 < (z.1 : ℝ) * (|ε * z.2.1.1.2| + 1) := by positivity
          linarith
        · rw [← h0]; simpa using h1⟩,
    fun i h => by
      have h1 := z.2.2 i h
      show 0 < ε * (_ + _)
      rw [mul_add, mul_left_comm ε (z.1 : ℝ), ← mul_assoc ε ε, hε2, one_mul, mul_left_comm ε]
      rcases z.1.2.1.lt_or_eq with h0 | h0
      · have h2 : 0 ≤ (1 - (z.1 : ℝ)) * (ε * z.2.1.1.2) :=
          mul_nonneg (by linarith [z.1.2.2]) h1.le
        have h3 : 0 < (z.1 : ℝ) * (|ε * z.2.1.1.2| + 1) := by positivity
        linarith
      · rw [← h0]; simpa using h1⟩, by fun_prop⟩
  let a₀ : SlitPlane g ε := ⟨⟨(0, ε), hne _ fun i _ => by rw [hε2]; exact one_pos⟩,
    fun i _ => by rw [hε2]; exact one_pos⟩
  have hup : ∀ z : I × SlitPlane g ε,
      0 < ε * ((1 - (z.1 : ℝ)) * (ε * (|ε * z.2.1.1.2| + 1)) + z.1 * ε) := fun z => by
    rw [show ε * ((1 - (z.1 : ℝ)) * (ε * (|ε * z.2.1.1.2| + 1)) + z.1 * ε) =
      (ε * ε) * ((1 - (z.1 : ℝ)) * (|ε * z.2.1.1.2| + 1) + z.1) by ring, hε2, one_mul]
    nlinarith [z.1.2.1, z.1.2.2, abs_nonneg (ε * z.2.1.1.2)]
  let H₂ : C(I × SlitPlane g ε, SlitPlane g ε) := ⟨fun z => ⟨⟨((1 - (z.1 : ℝ)) * z.2.1.1.1,
      (1 - (z.1 : ℝ)) * (ε * (|ε * z.2.1.1.2| + 1)) + z.1 * ε), hne _ fun _ _ => hup z⟩,
    fun _ _ => hup z⟩, by fun_prop⟩
  have : ContractibleSpace (SlitPlane g ε) := by
    rw [contractible_iff_id_nullhomotopic]
    refine ⟨a₀, ContinuousMap.Homotopic.trans (g := f) ⟨⟨H₁, fun w => ?_, fun w => ?_⟩⟩
      ⟨⟨H₂, fun w => ?_, fun w => ?_⟩⟩⟩ <;> refine Subtype.ext (Subtype.ext ?_) <;>
      simp [H₁, H₂, f, a₀]
  exact SimplyConnectedSpace.paths_homotopic l (Path.refl a)

/-- The number of centres to the left of a point. -/
def leftCount (g : ℕ) (x : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin g => 3 * (((i : ℕ) : ℝ) + 1) < x).card

/-- Values on the paths of the punctured plane that are trivial on the paths avoiding the rays
downwards from the centres and change by given values along those avoiding the rays upwards. -/
theorem exists_planeValue {G : Type*} [Group G] (k : ℕ → G) :
    ∃ Ψ : ∀ a b : PuncturedPlane g, Quotient a b → G,
      (∀ (a b c : PuncturedPlane g) (γ : Quotient a b) (δ : Quotient b c),
        Ψ a c (γ.trans δ) = Ψ b c δ * Ψ a b γ) ∧
      (∀ (a b : PuncturedPlane g) (γ : Path a b),
        (∀ t, ∀ i : Fin g, (γ t).1.1 = 3 * (((i : ℕ) : ℝ) + 1) → 0 < (γ t).1.2) →
          Ψ a b (mk γ) = 1) ∧
      ∀ (a b : PuncturedPlane g) (γ : Path a b),
        (∀ t, ∀ i : Fin g, (γ t).1.1 = 3 * (((i : ℕ) : ℝ) + 1) → (γ t).1.2 < 0) →
          Ψ a b (mk γ) = k (leftCount g b.1.1) * (k (leftCount g a.1.1))⁻¹ := by
  classical
  let A : Set (PuncturedPlane g) :=
    {w | ∀ i : Fin g, w.1.1 = 3 * (((i : ℕ) : ℝ) + 1) → 0 < (1 : ℝ) * w.1.2}
  let B : Set (PuncturedPlane g) :=
    {w | ∀ i : Fin g, w.1.1 = 3 * (((i : ℕ) : ℝ) + 1) → 0 < (-1 : ℝ) * w.1.2}
  have hopen : ∀ ε : ℝ, IsOpen {w : PuncturedPlane g |
      ∀ i : Fin g, w.1.1 = 3 * (((i : ℕ) : ℝ) + 1) → 0 < ε * w.1.2} := fun ε => by
    simp only [ofPred_forall]
    refine isOpen_iInter_of_finite fun i => ?_
    rw [show {w : PuncturedPlane g | w.1.1 = 3 * (((i : ℕ) : ℝ) + 1) → 0 < ε * w.1.2} =
        ({w : PuncturedPlane g | w.1.1 ≠ 3 * (((i : ℕ) : ℝ) + 1)} ∪ {w | 0 < ε * w.1.2}) by
      ext w; simp [imp_iff_not_or]]
    exact (isOpen_ne_fun (by fun_prop) continuous_const).union
      (isOpen_lt continuous_const (by fun_prop))
  have : LocallyPathConnectedSpace (PuncturedPlane g) := by
    refine IsOpen.locallyPathConnectedSpace (U := {w : ℝ × ℝ |
      ∀ i : Fin g, w ≠ (3 * (((i : ℕ) : ℝ) + 1), 0)}) ?_
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_ne
  let h : PuncturedPlane g → G := fun w => k (leftCount g w.1.1)
  obtain ⟨Ψ, hΨ, hΨA, hΨB⟩ := exists_pathValue_of_two_open (A := A) (B := B) (G := G)
    (hopen 1) (hopen (-1)) (fun w => by
      by_contra hc
      simp only [A, B, mem_ofPred_eq, not_or, not_forall, exists_prop, not_lt] at hc
      obtain ⟨⟨i, hi, hi'⟩, ⟨l, hl, hl'⟩⟩ := hc
      have hy : w.1.2 = 0 := by linarith
      exact w.2 i (Prod.ext hi hy))
    (fun a => ⟨univ, univ_mem, fun b l _ => loop_homotopic_refl 1 (Or.inl rfl) l⟩)
    (fun a => ⟨univ, univ_mem, fun b l _ => loop_homotopic_refl (-1) (Or.inr rfl) l⟩)
    (fun _ _ _ => 1) (fun _ _ _ _ _ => (one_mul 1).symm)
    (fun a b _ => h b.1 * (h a.1)⁻¹) (fun a b c _ _ => by group)
    (fun a b a' b' p q hpq => by
      have he : leftCount g a'.1.1.1 = leftCount g b'.1.1.1 := by
        unfold leftCount
        congr 1
        refine Finset.filter_congr fun i _ => ?_
        set c : ℝ := 3 * (((i : ℕ) : ℝ) + 1)
        let u : I → ℝ := fun t => (q t).1.1.1
        have hu : Continuous u := by fun_prop
        have hne : ∀ t, u t ≠ c := fun t ht => by
          have h1 : 0 < (-1 : ℝ) * (q t).1.1.2 := (q t).2 i ht
          have h2 : 0 < (1 : ℝ) * (p t).1.1.2 := (p t).2 i (by rw [hpq t]; exact ht)
          rw [hpq t] at h2
          linarith
        have hu0 : u 0 = a'.1.1.1 := by simp [u]
        have hu1 : u 1 = b'.1.1.1 := by simp [u]
        rw [← hu0, ← hu1]
        constructor <;> intro h' <;> by_contra h'' <;> rw [not_lt] at h''
        · obtain ⟨t, ht⟩ := intermediate_value_univ (1 : I) 0 hu ⟨h'', h'.le⟩
          exact hne t ht
        · obtain ⟨t, ht⟩ := intermediate_value_univ (0 : I) 1 hu ⟨h'', h'.le⟩
          exact hne t ht
      simp [h, he])
  have hA : ∀ {a b : PuncturedPlane g} (γ : Path a b), (∀ t, γ t ∈ A) → Ψ a b (mk γ) = 1 := by
    intro a b γ hγ
    let γ' : Path (⟨a, by simpa using hγ 0⟩ : A) ⟨b, by simpa using hγ 1⟩ :=
      { toFun := fun t => ⟨γ t, hγ t⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext γ.source
        target' := Subtype.ext γ.target }
    have := hΨA _ _ (mk γ')
    rwa [← Path.Homotopic.Quotient.mk_map,
      show γ'.map continuous_subtype_val = γ from Path.ext rfl] at this
  have hB : ∀ {a b : PuncturedPlane g} (γ : Path a b), (∀ t, γ t ∈ B) →
      Ψ a b (mk γ) = h b * (h a)⁻¹ := by
    intro a b γ hγ
    let γ' : Path (⟨a, by simpa using hγ 0⟩ : B) ⟨b, by simpa using hγ 1⟩ :=
      { toFun := fun t => ⟨γ t, hγ t⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext γ.source
        target' := Subtype.ext γ.target }
    have := hΨB _ _ (mk γ')
    rwa [← Path.Homotopic.Quotient.mk_map,
      show γ'.map continuous_subtype_val = γ from Path.ext rfl] at this
  exact ⟨Ψ, hΨ, fun a b γ hγ => hA γ fun t i hi => by simpa using hγ t i hi,
    fun a b γ hγ => hB γ fun t i hi => by simpa using hγ t i hi⟩

/-- Homomorphisms of the fundamental group of the punctured plane with prescribed values on the
loops around the holes. -/
theorem exists_planeHom {G : Type*} [Group G] (X : ℕ → G) :
    ∃ f : FundamentalGroup (PuncturedPlane g) (planeMap g (base g)) →* G, ∀ k < g,
      f (FundamentalGroup.mapOfEq (planeMap g) rfl ((loops g).x k)) = X k ∧
        f (FundamentalGroup.mapOfEq (planeMap g) rfl ((loops g).s k)) = 1 := by
  obtain ⟨Ψ, hΨ, hA, hB⟩ := exists_planeValue (g := g) fun m => (prefixProd X m)⁻¹
  let h : PuncturedPlane g → G := fun w => (prefixProd X (leftCount g w.1.1))⁻¹
  let f : FundamentalGroup (PuncturedPlane g) (planeMap g (base g)) →* G :=
    MonoidHom.mk' (fun γ => Ψ _ _ γ) fun γ δ => hΨ _ _ _ δ γ
  have h0 : h (planeMap g (base g)) = 1 := by
    have : leftCount g (-(3 * (g : ℝ) + 2)) = 0 := by
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ => not_lt.2 ?_)
      have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      linarith [Nat.cast_nonneg (α := ℝ) g]
    show (prefixProd X (leftCount g (incl (base g) 0)))⁻¹ = 1
    rw [show incl (base g) 0 = -(3 * (g : ℝ) + 2) by simp, this, prefixProd_zero, inv_one]
  have h1 : ∀ k ≤ g, h (planeMap g (rightEnd g k)) = (prefixProd X k)⁻¹ := by
    intro k hk
    have hx : incl (rightEnd g k) 0 = 3 * (k : ℝ) + 2 := by
      rw [rightEnd, incl_lift true (inRegion_segment hk (by linarith) (Or.inr (by linarith))
        le_rfl)]
      simp
    have : leftCount g (3 * (k : ℝ) + 2) = k := by
      rw [leftCount, show (Finset.univ.filter fun i : Fin g =>
          3 * (((i : ℕ) : ℝ) + 1) < 3 * (k : ℝ) + 2) =
          Finset.univ.filter fun i : Fin g => (i : ℕ) < k from ?_]
      · simp [Fin.card_filter_val_lt, hk]
      refine Finset.filter_congr fun i _ => ⟨fun hi => ?_, fun hi => ?_⟩
      · by_contra hle
        have : (k : ℝ) ≤ (i : ℕ) := by exact_mod_cast not_lt.1 hle
        linarith
      · have : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast hi
        linarith
    show (prefixProd X (leftCount g (incl (rightEnd g k) 0)))⁻¹ = _
    rw [hx, this]
  have hquarter : ∀ (s τ : Bool) (k : ℕ) (γ : Path (base g) (rightEnd g k)),
      range γ ⊆ quarter g (s, τ) → k ≤ g →
      Ψ _ _ (mk (γ.map (planeMap g).continuous)) = if s then 1 else (prefixProd X k)⁻¹ := by
    intro s τ k γ hγ hk
    have hmem : ∀ t, ∀ i : Fin g, (planeMap g (γ t)).1.1 = 3 * (((i : ℕ) : ℝ) + 1) →
        0 < sign s * (planeMap g (γ t)).1.2 := fun t i hi =>
      lt_of_le_of_ne (hγ ⟨t, rfl⟩).1 fun e => by
        refine (planeMap g (γ t)).2 i (Prod.ext hi ?_)
        cases s <;> simp [sign] at e ⊢ <;> linarith
    cases s with
    | true => rw [if_pos rfl, hA _ _ _ fun t i hi => by simpa [sign] using hmem t i hi]
    | false =>
      rw [if_neg (by simp), hB _ _ _ fun t i hi => by simpa [sign] using hmem t i hi]
      show h _ * (h _)⁻¹ = _
      rw [h0, h1 k hk]
      group
  have hcross : ∀ (q q' : Bool × Bool) (k : ℕ), k ≤ g →
      f (FundamentalGroup.mapOfEq (planeMap g) rfl (crossing g q q' k)) =
        (if q.1 then 1 else (prefixProd X k)⁻¹)⁻¹ * if q'.1 then 1 else (prefixProd X k)⁻¹ := by
    intro q q' k hk
    set γ := (joinedIn_base (rightEnd_mem (g := g) k q)).somePath
    set γ' := (joinedIn_base (rightEnd_mem (g := g) k q')).somePath
    have hγ := hquarter q.1 q.2 k γ
      (range_subset_iff.2 (joinedIn_base (rightEnd_mem k q)).somePath_mem) hk
    have hγ' := hquarter q'.1 q'.2 k γ'
      (range_subset_iff.2 (joinedIn_base (rightEnd_mem k q')).somePath_mem) hk
    have hsymm : ∀ {a b : PuncturedPlane g} (c : Quotient a b), Ψ _ _ c.symm = (Ψ _ _ c)⁻¹ :=
      fun {a b} c => by
        have h1 := hΨ _ _ _ c c.symm
        have h2 := hΨ a a a (.refl a) (.refl a)
        rw [Path.Homotopic.Quotient.refl_trans] at h2
        have h3 : Ψ a a (.refl a) = 1 := mul_eq_left.1 h2.symm
        rw [Path.Homotopic.Quotient.trans_symm, h3] at h1
        exact eq_inv_of_mul_eq_one_left h1.symm
    show Ψ _ _ (FundamentalGroup.mapOfEq (planeMap g) rfl (crossing g q q' k)) = _
    rw [crossing, switch, ray, ray, ← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_trans, FundamentalGroup.mapOfEq_apply]
    refine (congrArg (Ψ _ _) ((Path.Homotopic.Quotient.cast_rfl_rfl _).trans ?_)).trans
      ((hΨ _ _ _ (mk (γ'.map (planeMap g).continuous))
        (mk (γ.map (planeMap g).continuous)).symm).trans (by rw [hsymm, hγ, hγ']))
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
    show mk ((γ'.trans γ.symm).map (planeMap g).continuous) = _
    rw [Path.map_trans]
    rfl
  refine ⟨f, fun k hk => ⟨?_, ?_⟩⟩
  · simp only [loops, upperLoop, map_mul, map_inv, hcross _ _ k hk.le, hcross _ _ (k + 1) hk]
    simp [prefixProd_succ]
  · simp only [loops, arcLoop, map_inv, hcross _ _ k hk.le]
    simp

/-- The collar at a level followed by the projection is homotopic to the projection. -/
theorem planeMap_homotopic_collar (s : openUnitInterval) :
    (planeMap g).Homotopic ((handlebodyPlane g).comp
      ⟨fun p => StandardCollar.collar g (p, s),
        (StandardCollar.contMDiff_collar g).continuous.comp (by fun_prop)⟩) := by
  let τ : Surface g → ℝ := fun p =>
    (StandardCollar.sink g (StandardCollar.levelPoint g (p, s))).2
  have hspec : ∀ p, StandardCollar.sink g (StandardCollar.levelPoint g (p, s)) ∈
      StandardCollar.band g ∧ StandardCollar.climb g
        (StandardCollar.sink g (StandardCollar.levelPoint g (p, s))) =
        StandardCollar.levelPoint g (p, s) :=
    fun p => StandardCollar.sink_spec g (StandardCollar.levelPoint_snd_mem g (p, s))
  have hfst : ∀ p, (StandardCollar.sink g (StandardCollar.levelPoint g (p, s))).1 = p :=
    fun p => congrArg Prod.fst (hspec p).2
  have hpos : ∀ p, 0 < τ p := fun p => (StandardCollar.rounded_normalMap_pos_iff g (hspec p).1).1
    (StandardCollar.rounded_pos g (p, s))
  have hτc : Continuous τ := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    have h1 : Continuous fun q : Surface g => StandardCollar.levelPoint g (q, s) :=
      (StandardCollar.contMDiff_levelPoint g).continuous.comp (by fun_prop)
    exact continuous_snd.continuousAt.comp ((StandardCollar.contMDiffAt_sink g
      (StandardCollar.levelPoint_snd_mem g (p, s))).continuousAt.comp'
        (f := fun q : Surface g => StandardCollar.levelPoint g (q, s)) h1.continuousAt)
  let N : I × Surface g → Space := fun z => StandardCollar.normalMap g (z.2, z.1 * τ z.2)
  have hN : ∀ z : I × Surface g, 0 ≤ rounded g (N z) := fun z => by
    rcases z.1.2.1.lt_or_eq with h0 | h0
    · refine ((StandardCollar.rounded_normalMap_pos_iff g ?_).2
        (mul_pos h0 (hpos z.2))).le
      have hb := (hspec z.2).1.2
      refine ⟨mem_univ _, ?_, ?_⟩
      · exact lt_of_lt_of_le (by linarith [(StandardCollar.width_spec g).1])
          (mul_pos h0 (hpos z.2)).le
      · exact lt_of_le_of_lt (mul_le_of_le_one_left (hpos z.2).le z.1.2.2) hb.2
    · simp only [N, ← h0, zero_mul, StandardCollar.rounded_normalMap_zero, le_refl]
  refine ⟨⟨⟨fun z => ⟨(N z 0, N z 1), fun i => InRegion.ne_centre (fun k => ?_) i⟩, ?_⟩, ?_, ?_⟩⟩
  · have h0 : 0 ≤ profile g (N z) := by
      have := hN z; unfold rounded at this; nlinarith [sq_nonneg (N z 2)]
    have h := factor_nonneg h0 k
    cases k <;> simpa [factor] using h
  · have := (StandardCollar.contMDiff_normalMap g).continuous
    exact Continuous.subtype_mk (by fun_prop) _
  · intro p
    refine Subtype.ext ?_
    simp [N, planeMap, plane, StandardCollar.normalMap]
  · intro p
    refine Subtype.ext ?_
    have e : StandardCollar.sink g (StandardCollar.levelPoint g (p, s)) = (p, τ p) :=
      Prod.ext (hfst p) rfl
    simp [N, handlebodyPlane, StandardCollar.collar, squeeze, e]

end Canon.StandardSurface

end
