import Canon.Lemmas.Links2.LittleDiscs.InfinityOperad
import Canon.Lemmas.Links2.LittleDiscs.Intervals
import Canon.Published2.LittleDiscs.Operators
import Canon.Published2.LittleDiscs.RightModule
import Canon.Published2.LittleDiscs.Sanity

/-!
# Tests for the category of operators of the little discs

* Composition of morphisms is composition of the embeddings of discs.
* One disc has the frames as automorphisms.
* The category of discs consists of the operations that forget no disc.
* In the plane two little discs can be exchanged by a path, on the line they cannot.
* On the line the little discs are the little cubes of dimension one.
-/

namespace Published2.LittleDiscsOperatorsSanity

open CategoryTheory Operad Published2.LittleDiscs Metric InfinityCat

section

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G] [TopologicalSpace G]
  {ρ : G →* (E ≃ₗᵢ[ℝ] E)} {hρ : Continuous fun p : G × E => ρ p.1 p.2}

/-- The embedding of the composite `f ≫ g` is the embedding of `f` followed by that of `g`. -/
theorem embedding_comp {l m n : Operators ρ hρ} (f : l ⟶ m) (g : m ⟶ n) {s : Fin l}
    (h : ((f ≫ g).slot s).isSome) (v : ball (0 : E) 1) :
    ∃ (hs : (f.slot s).isSome) (ht : (g.slot (f.embedding ρ (⟨s, hs⟩, v)).1).isSome),
      (f ≫ g).embedding ρ (⟨s, h⟩, v)
        = g.embedding ρ (⟨_, ht⟩, (f.embedding ρ (⟨s, hs⟩, v)).2) :=
  LittleDiscsSanity.embedding_comp ρ g f h v

/-- An endomorphism of one disc is an isomorphism exactly when it turns the disc in its place by a
frame. -/
theorem isIso_iff (f : Operation E G (Fin 1) (Fin 1)) :
    IsIso (C := Operators ρ hρ) (X := (1 : ℕ)) (Y := (1 : ℕ)) f ↔
      ∃ g : G, f.slot 0 = some (0, unitDisc E, g) := by
  constructor
  · rintro ⟨f', hf, -⟩
    have h : (f.slot 0).bind (fun x => (f'.slot x.1).map fun y => (y.1, compDisc ρ y.2 x.2)) =
        some (0, ⟨1, 0, one_pos, by simp, fun _ => rfl⟩, 1) :=
      congrFun (congrArg Operation.slot hf) (0 : Fin 1)
    obtain ⟨⟨j, d, g⟩, hd, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨_, d', g'⟩, -, h⟩ := Option.map_eq_some_iff.1 h
    have h₁ : d'.radius * d.radius = 1 := congrArg (fun x => x.2.1.radius) h
    have h₂ := d.radius_add_norm_le
    have h₃ := d'.radius_add_norm_le
    have h₄ := norm_nonneg d.centre
    have h₅ := norm_nonneg d'.centre
    have h₆ : d.radius = 1 := by nlinarith [d.radius_pos, d'.radius_pos]
    have h₇ : d.centre = 0 := norm_le_zero_iff.1 (by linarith)
    refine ⟨g, ?_⟩
    obtain rfl := Subsingleton.elim j 0
    rw [hd]
    exact congrArg (fun d => some ((0 : Fin 1), d, g)) (LittleDisk.ext h₆ h₇)
  · rintro ⟨g, hg⟩
    have h {a b : G} (hab : b * a = 1) {c c' : Operation E G (Fin 1) (Fin 1)}
        (hc : c.slot 0 = some (0, unitDisc E, a)) (hc' : c'.slot 0 = some (0, unitDisc E, b)) :
        c'.comp ρ c = .ofEquiv (.refl _) := by
      refine Operation.ext (funext fun s => ?_)
      obtain rfl := Subsingleton.elim s 0
      simp only [Operation.comp, hc, hc', Option.bind_some, Option.map_some, compDisc_unitDisc_mul,
        hab]
      rfl
    exact ⟨single 0 (unitDisc E, g⁻¹), h (inv_mul_cancel g) hg rfl, h (mul_inv_cancel g) rfl hg⟩

/-- The category of discs, as a subcategory of the category of operators. -/
def ofDiscs : Discs ρ ⥤ Operators ρ hρ where
  obj n := n.card
  map c := c.1

/-- The morphisms of the category of discs are the operations that forget no disc. -/
theorem existsUnique_ofDiscs_map_iff {m n : Discs ρ} (c : Operation E G (Fin m.card) (Fin n.card)) :
    (∃! c' : m ⟶ n, (ofDiscs (hρ := hρ)).map c' = c) ↔ ∀ i, (c.slot i).isSome :=
  ⟨fun ⟨c', h, _⟩ => h ▸ c'.2, fun h => ⟨⟨c, h⟩, rfl, fun _ h' => Subtype.ext h'⟩⟩

end

section Exchange

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The little disc of radius `1 / 2` with the centre `c`. -/
noncomputable def half (c : E) (hc : ‖c‖ = 1 / 2) : LittleDisk E :=
  ⟨1 / 2, c, by norm_num, by rw [hc]; norm_num, fun h => by
    rw [Subsingleton.elim c 0, norm_zero] at hc
    norm_num at hc⟩

/-- Two little discs of radius `1 / 2` side by side, with the centres `-c` and `c`. -/
noncomputable def pair (c : E) (hc : ‖c‖ = 1 / 2) : Operation E Unit (Fin 2) (Fin 1) :=
  ⟨![some (0, half (-c) (by rwa [norm_neg]), ()), some (0, half c hc, ())], by
    have h : ‖c + c‖ = 1 := by
      rw [← two_smul ℝ c, norm_smul, hc]
      norm_num
    have h' : ‖-c - c‖ = 1 := by rw [← neg_add', norm_neg, h]
    intro i i' j d d' hne hi hi'
    fin_cases i <;> fin_cases i' <;> simp at hne hi hi' <;> obtain ⟨rfl, rfl⟩ := hi <;>
      obtain ⟨-, rfl⟩ := hi' <;> rw [LittleDisk.apart_iff] <;>
        simp only [half, h, h', sub_neg_eq_add] <;> norm_num⟩

/-- Shrinking a disc is joined to the identity by a path. -/
theorem exists_joined_ne (h : Continuous fun p : Unit × ℝ => (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) p.1 p.2) :
    ∃ (X : Operators 1 h) (f : X ⟶ X), f ≠ 𝟙 X ∧ Joined (𝟙 X) f := by
  have e : single 0 (unitDisc ℝ, ()) = (.ofEquiv (.refl _) : Operation ℝ Unit (Fin 1) (Fin 1)) :=
    Operation.ext (funext fun s => by obtain rfl := Subsingleton.elim s 0; rfl)
  refine ⟨(1 : ℕ), single 0 (half (1 / 2 : ℝ) (by norm_num), ()), fun he => ?_, ?_⟩
  · have h : (1 / 2 : ℝ) = 1 := congrArg (fun x => x.2.1.radius)
      (Option.some.inj (congrFun (congrArg Operation.slot he) (0 : Fin 1)))
    norm_num at h
  · exact (congrArg (Joined · _) e).mp (joined_single 0 (half (1 / 2 : ℝ) (by norm_num), ()))

/-- The two discs exchanged. -/
theorem relabel_pair (c : E) (hc : ‖c‖ = 1 / 2) :
    (pair c hc).relabel (Equiv.swap 0 1) (Equiv.refl _) = pair (-c) (by rwa [norm_neg]) := by
  refine Operation.ext (funext fun i => ?_)
  fin_cases i <;> simp [Operation.relabel, pair]

/-- In the plane two little discs can be exchanged by a path of pairs of little discs. -/
theorem joined_pair_plane :
    Joined (pair (1 / 2 : ℂ) (by norm_num)) (pair (-(1 / 2) : ℂ) (by norm_num)) := by
  have hc (s : unitInterval) : ‖Complex.exp ((Real.pi * s : ℝ) * Complex.I) / 2‖ = 1 / 2 := by
    rw [norm_div, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have h (c : unitInterval → ℂ) (hc : ∀ s, ‖c s‖ = 1 / 2) (hc' : Continuous c) :
      Continuous fun s => Operation.code (some ((0 : Fin 1), half (c s) (hc s), ())) := by
    have h : Continuous fun s => half (c s) (hc s) :=
      continuous_induced_rng.2 (continuous_const.prodMk hc')
    exact continuous_inr.comp
      ((continuous_sigmaMk (σ := fun _ : Fin 1 => LittleDisk ℂ × Unit) (i := 0)).comp
        (h.prodMk continuous_const))
  refine ⟨⟨⟨fun s => pair _ (hc s), Operation.isInducing_code_slot.continuous_iff.2
    (continuous_pi fun i => ?_)⟩, ?_, ?_⟩⟩
  · fin_cases i
    · exact h _ _ (by fun_prop)
    · exact h _ _ (by fun_prop)
  · simp
  · simp [neg_div]

/-- On the line two little discs cannot be exchanged. -/
theorem not_joined_pair_line :
    ¬ Joined (pair (1 / 2 : ℝ) (by norm_num)) (pair (-(1 / 2) : ℝ) (by norm_num)) := by
  rintro ⟨p⟩
  let x : Unit ⊕ (Σ _ : Fin 1, LittleDisk ℝ × Unit) → ℝ :=
    Sum.elim (fun _ => 0) fun d => d.2.1.centre
  have hd : Continuous fun d : LittleDisk ℝ => (d.radius, d.centre) := continuous_induced_dom
  have hx : Continuous x := continuous_sum_dom.2 ⟨continuous_const, continuous_sigma fun _ =>
    (continuous_snd.comp hd).comp continuous_fst⟩
  let f (s : unitInterval) : ℝ :=
    x (Operation.code ((p s).slot 1)) - x (Operation.code ((p s).slot 0))
  have hf : Continuous f := by
    have h (i : Fin 2) := hx.comp ((continuous_apply i).comp
      (Operation.isInducing_code_slot.continuous.comp p.continuous))
    exact (h 1).sub (h 0)
  have hi (s i) : (p s).index i = some 0 := by
    have h := (Operation.isLocallyConstant_index.comp_continuous
      p.continuous).apply_eq_of_preconnectedSpace s 0
    refine (congrFun (h.trans (congrArg Operation.index p.source)) i).trans ?_
    fin_cases i <;> rfl
  have h₀ : f 0 = 1 := by
    simp only [f, p.source]
    show (1 / 2 : ℝ) - -(1 / 2) = 1
    norm_num
  have h₁ : f 1 = -1 := by
    simp only [f, p.target]
    show -(1 / 2 : ℝ) - - -(1 / 2) = -1
    norm_num
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hf (c := 0) ⟨1, by rw [h₁]; norm_num⟩
    ⟨0, by rw [h₀]; norm_num⟩
  obtain ⟨⟨j, d⟩, hd₀, hj⟩ := Option.map_eq_some_iff.1 (hi s 0)
  obtain ⟨⟨j', d'⟩, hd₁, hj'⟩ := Option.map_eq_some_iff.1 (hi s 1)
  obtain rfl : j = 0 := hj
  obtain rfl : j' = 0 := hj'
  have h := (LittleDisk.apart_iff _ _).1 ((p s).apart 1 0 0 d' d (by simp) hd₁ hd₀)
  have hs' : f s = d'.1.centre - d.1.centre := by
    simp only [f, hd₀, hd₁]
    rfl
  rw [← hs', hs, norm_zero] at h
  linarith [d.1.radius_pos, d'.1.radius_pos]

end Exchange

/-- On the line the category of operators of the little discs is that of the little cubes of
dimension one, as a simplicial category. -/
theorem line_iso_cubes :
    toCubes.comp SSet ofCubes = EnrichedFunctor.id SSet (UnframedOperators ℝ) ∧
      ofCubes.comp SSet toCubes = EnrichedFunctor.id SSet (CubeFam 1) :=
  ⟨toCubes_comp_ofCubes, ofCubes_comp_toCubes⟩

/-- The framed little discs of the plane, with the rotations as frames. -/
noncomputable example : Type :=
  Operators rotation (by
    have h : Continuous fun p : Circle × ℂ => (p.1 : ℂ) * p.2 := by fun_prop
    exact h)

end Published2.LittleDiscsOperatorsSanity
