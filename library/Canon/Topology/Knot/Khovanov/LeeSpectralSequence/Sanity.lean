import Canon.Topology.Knot.Khovanov.LeeSpectralSequence
import Canon.Algebra.Homology.SpectralSequence.Filtered
import Canon.Homology.FiniteFiltration
import Canon.Lemmas.Khovanov.OneCrossingCube
import Canon.Topology.Knot.Khovanov.Basic.Widening.FurtherChecks
import Canon.Topology.Knot.Khovanov.Lee.Models.Curl
import Canon.Topology.Knot.Khovanov.Lee.Sanity
import Canon.Topology.Knot.Khovanov.Lee.Widening.CheckCounitMerge

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace FilteredChainMapTests

/-- The endomorphism `(x, y) ↦ (y, 0)` of `ℤ × ℤ`; its square is zero. -/
def shift : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ := (LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ ℤ)

theorem shift_apply (p : ℤ × ℤ) : shift p = (p.2, 0) := rfl

theorem shift_comp_shift : shift ∘ₗ shift = 0 := LinearMap.ext fun _ => rfl

/-- Test complex: `ℤ × ℤ` in every degree, with differential `(x, y) ↦ (y, 0)` from each degree to
the next. -/
def K : CochainComplex (ModuleCat.{0} ℤ) ℤ where
  X _ := ModuleCat.of ℤ (ℤ × ℤ)
  d n m := if n + 1 = m then ModuleCat.ofHom shift else 0
  shape n m h := by
    have h' : ¬ n + 1 = m := h
    simp only [h', if_false]
  d_comp_d' n m l h h' := by
    have h1 : n + 1 = m := h
    have h2 : m + 1 = l := h'
    simp only [h1, h2, if_true]
    rw [← ModuleCat.ofHom_comp, shift_comp_shift]
    rfl

theorem K_d_succ (n : ℤ) (p : K.X n) : (K.d n (n + 1)).hom p = ((p : ℤ × ℤ).2, (0 : ℤ)) := by
  simp only [K, if_true]
  rfl

/-- The two-step filtration `0 = C₂ ⊂ C₁ = ℤ × 0 ⊂ C₀ = ℤ × ℤ` of `ℤ × ℤ`, with `C_i = 0` above
and `C_i = ℤ × ℤ` below. -/
def C₀ (i : ℤ) : Submodule ℤ (ℤ × ℤ) where
  carrier := {p | (1 ≤ i → p.2 = 0) ∧ (2 ≤ i → p.1 = 0)}
  add_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨fun h => by simp [h1 h, h3 h], fun h => by simp [h2 h, h4 h]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' := by
    rintro c a ⟨h1, h2⟩
    exact ⟨fun h => by simp [h1 h], fun h => by simp [h2 h]⟩

/-- The filtration of `K` that is `C₀` in every degree. -/
def C (i n : ℤ) : Submodule ℤ (K.X n) := C₀ i

theorem mem_C {i n : ℤ} {p : K.X n} :
    p ∈ C i n ↔ (1 ≤ i → (p : ℤ × ℤ).2 = 0) ∧ (2 ≤ i → (p : ℤ × ℤ).1 = 0) := Iff.rfl

/-- The one-step filtration `0 = T₁ ⊂ T₀ = ℤ × ℤ`. -/
def T₀ (i : ℤ) : Submodule ℤ (ℤ × ℤ) where
  carrier := {p | 1 ≤ i → p = 0}
  add_mem' := by
    intro a b h1 h2 h
    rw [h1 h, h2 h, add_zero]
  zero_mem' := fun _ => rfl
  smul_mem' := by
    intro c a h1 h
    rw [h1 h, smul_zero]

/-- The filtration of `K` that is `T₀` in every degree. -/
def T (i n : ℤ) : Submodule ℤ (K.X n) := T₀ i

theorem mem_T {i n : ℤ} {p : K.X n} : p ∈ T i n ↔ (1 ≤ i → (p : ℤ × ℤ) = 0) := Iff.rfl

/-- `C` is a finite length filtration of `K` by subcomplexes, with `C₀ = K` and `C₂ = 0`: an
example of the source's kind. -/
def filtrationC : K.FiniteFiltration where
  F := C
  antitone n i j hij p hp :=
    mem_C.2 ⟨fun h => (mem_C.1 hp).1 (h.trans hij), fun h => (mem_C.1 hp).2 (h.trans hij)⟩
  d_mem i n m p hp := by
    by_cases h : n + 1 = m
    · subst h
      rw [K_d_succ]
      exact mem_C.2 ⟨fun _ => rfl, fun h2 => (mem_C.1 hp).1 (by omega)⟩
    · have h0 : K.d n m = 0 := K.shape n m h
      rw [h0]
      exact Submodule.zero_mem _
  exists_eq_top := ⟨0, fun n => by
    ext p
    simp only [Submodule.mem_top, iff_true]
    exact mem_C.2 ⟨fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩⟩
  exists_eq_bot := ⟨2, fun n => by
    ext p
    simp only [Submodule.mem_bot]
    constructor
    · intro hp
      exact Prod.ext ((mem_C.1 hp).2 le_rfl) ((mem_C.1 hp).1 (by norm_num))
    · rintro rfl
      exact Submodule.zero_mem _⟩

/-- The chain map of `K` that is `(x, y) ↦ (y, 0)` in every degree. -/
def shiftHom : K ⟶ K where
  f _ := ModuleCat.ofHom shift
  comm' n m h := by
    have h1 : n + 1 = m := h
    simp only [K, h1, if_true]

theorem shiftHom_f (n : ℤ) (p : K.X n) : (shiftHom.f n).hom p = ((p : ℤ × ℤ).2, (0 : ℤ)) := rfl

/-- The vector `(0, 1)` in degree `0` of `K`. -/
def e₂ : K.X 0 := ((0, 1) : ℤ × ℤ)

/-- The vector `(1, 0)` in degree `0` of `K`. -/
def e₁ : K.X 0 := ((1, 0) : ℤ × ℤ)

theorem e₁_mem_C_one : e₁ ∈ C 1 0 := mem_C.2 ⟨fun _ => rfl, fun h => absurd h (by norm_num)⟩

theorem e₂_mem_C_zero : e₂ ∈ C 0 0 :=
  mem_C.2 ⟨fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩

open HomologicalComplex.Hom

/-- The tests below are stated with `C`, the family of submodules of the finite length filtration
`filtrationC`. -/
theorem filtrationC_F : filtrationC.F = C := rfl

/-- Example: `(x, y) ↦ (y, 0)` raises the filtration `C` by one step, `f(C_i) ⊂ C_{i+1}`. -/
theorem shiftHom_isFilteredOfDegree_one : IsFilteredOfDegree C C 1 shiftHom := by
  intro i n p hp
  rw [shiftHom_f]
  exact mem_C.2 ⟨fun _ => rfl, fun h => (mem_C.1 hp).1 (by omega)⟩

/-- Non-example: `(x, y) ↦ (y, 0)` is not filtered of degree `2`: `(0, 1) ∈ C₀` goes to
`(1, 0) ∉ C₂ = 0`. -/
theorem shiftHom_not_isFilteredOfDegree_two : ¬ IsFilteredOfDegree C C 2 shiftHom := by
  intro h
  have h1 := h 0 0 e₂ e₂_mem_C_zero
  rw [shiftHom_f] at h1
  exact one_ne_zero ((mem_C.1 h1).2 (by norm_num))

/-- The identity of `K` respects `C`, and is not filtered of degree `1`: `(1, 0) ∈ C₁` and
`(1, 0) ∉ C₂`. -/
theorem id_isFilteredOfDegree_zero_not_one :
    IsFilteredOfDegree C C 0 (𝟙 K) ∧ ¬ IsFilteredOfDegree C C 1 (𝟙 K) := by
  refine ⟨fun i n p hp => ?_, fun h => ?_⟩
  · rw [add_zero]
    exact hp
  · have h1 := h 1 0 e₁ e₁_mem_C_one
    exact one_ne_zero ((mem_C.1 h1).2 (by norm_num))

/-- The identity from `K` with the filtration `C` to `K` with the filtration `T` does not respect
the filtrations (`C₁ ≠ 0 = T₁`); it is a filtered map of degree `-1`. The order of the two
filtrations matters: in the other direction the identity respects them. -/
theorem id_C_T_isFilteredOfDegree :
    IsFilteredOfDegree C T (-1) (𝟙 K) ∧ ¬ IsFilteredOfDegree C T 0 (𝟙 K) ∧
      IsFilteredOfDegree T C 0 (𝟙 K) := by
  refine ⟨fun i n p hp => ?_, fun h => ?_, fun i n p hp => ?_⟩
  · refine mem_T.2 fun hi => ?_
    exact Prod.ext ((mem_C.1 hp).2 (by omega)) ((mem_C.1 hp).1 (by omega))
  · have h1 := h 1 0 e₁ e₁_mem_C_one
    have h2 := congrArg Prod.fst (mem_T.1 h1 (by norm_num))
    exact one_ne_zero h2
  · refine mem_C.2 ⟨fun hi => ?_, fun hi => ?_⟩
    · exact congrArg Prod.snd (mem_T.1 hp (by omega))
    · exact congrArg Prod.fst (mem_T.1 hp (by omega))

end FilteredChainMapTests

namespace HomologicalComplex.Hom.IsFilteredOfDegree

universe u

variable {R : Type u} [CommRing R] {K K' K'' : CochainComplex (ModuleCat.{u} R) ℤ}
  {F : ℤ → (n : ℤ) → Submodule R (K.X n)} {F' : ℤ → (n : ℤ) → Submodule R (K'.X n)}
  {F'' : ℤ → (n : ℤ) → Submodule R (K''.X n)}

/-- The identity respects any filtration. -/
theorem id (F : ℤ → (n : ℤ) → Submodule R (K.X n)) : IsFilteredOfDegree F F 0 (𝟙 K) := by
  intro i n x hx
  rw [add_zero]
  exact hx

/-- Degrees add under composition. -/
theorem comp {k l : ℤ} {f : K ⟶ K'} {g : K' ⟶ K''} (hf : IsFilteredOfDegree F F' k f)
    (hg : IsFilteredOfDegree F' F'' l g) : IsFilteredOfDegree F F'' (k + l) (f ≫ g) := by
  intro i n x hx
  have h := hg (i + k) n _ (hf i n x hx)
  rw [add_assoc] at h
  exact h

/-- For a decreasing target filtration, a filtered map of degree `k` is one of each degree
`k' ≤ k`. -/
theorem of_le {k k' : ℤ} {f : K ⟶ K'} (hF' : ∀ n, Antitone fun i => F' i n) (hk : k' ≤ k)
    (hf : IsFilteredOfDegree F F' k f) : IsFilteredOfDegree F F' k' f :=
  fun i n x hx => hF' n (by omega : i + k' ≤ i + k) (hf i n x hx)

/-- The source's wording: `f` is filtered of degree `k` exactly when the image of `C_i` lies in
`C′_{i+k}` for every `i`, in each degree. -/
theorem iff_map_le {k : ℤ} {f : K ⟶ K'} :
    IsFilteredOfDegree F F' k f ↔ ∀ i n, (F i n).map (f.f n).hom ≤ F' (i + k) n := by
  constructor
  · rintro h i n _ ⟨x, hx, rfl⟩
    exact h i n x hx
  · intro h i n x hx
    exact h i n ⟨x, hx, rfl⟩

/-- `f` respects the filtrations exactly when `f(C_i) ⊂ C′_i` for every `i`, in each degree. -/
theorem zero_iff {f : K ⟶ K'} :
    IsFilteredOfDegree F F' 0 f ↔ ∀ i n, (F i n).map (f.f n).hom ≤ F' i n := by
  rw [iff_map_le]
  simp only [add_zero]

/-- The source's setting, finite length filtrations by subcomplexes: there every chain map is a
filtered map of some degree, namely `a - b` when `C′_a = C′` and `C_b = 0`. For arbitrary
families of submodules this fails. -/
theorem exists_of_finiteFiltration (G : K.FiniteFiltration) (G' : K'.FiniteFiltration)
    (f : K ⟶ K') : ∃ k, IsFilteredOfDegree G.F G'.F k f := by
  obtain ⟨b, hb⟩ := G.exists_eq_bot
  obtain ⟨a, ha⟩ := G'.exists_eq_top
  refine ⟨a - b, fun i n x hx => ?_⟩
  by_cases hi : b ≤ i
  · have h0 : x ∈ G.F b n := G.antitone n hi hx
    rw [hb, Submodule.mem_bot] at h0
    rw [h0, map_zero]
    exact Submodule.zero_mem _
  · have h1 : G'.F a n ≤ G'.F (i + (a - b)) n := G'.antitone n (by omega)
    refine h1 ?_
    rw [ha]
    exact Submodule.mem_top

/-- Link with the notion for linear maps: a chain map is filtered of degree `k` exactly when each
of its components is. -/
theorem iff_linearMap {k : ℤ} {f : K ⟶ K'} :
    IsFilteredOfDegree F F' k f ↔
      ∀ n, LinearMap.IsFilteredOfDegree (fun i => F i n) (fun i => F' i n) k (f.f n).hom := by
  constructor
  · rintro h n i _ ⟨x, hx, rfl⟩
    exact h i n x hx
  · intro h i n x hx
    exact h n i ⟨x, hx, rfl⟩

/-- The map induced on homology by a filtered chain map of degree `k` is filtered of degree `k`
for the induced filtrations of homology. -/
theorem homologyMap {k : ℤ} {f : K ⟶ K'} (hf : IsFilteredOfDegree F F' k f) (n : ℤ) :
    LinearMap.IsFilteredOfDegree (fun i => K.homologyFiltration F i n)
      (fun i => K'.homologyFiltration F' i n) k (HomologicalComplex.homologyMap f n).hom := by
  rintro i _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
  refine ⟨(HomologicalComplex.cyclesMap f n).hom c, ?_, ?_⟩
  · have h1 : (K'.iCycles n).hom ((HomologicalComplex.cyclesMap f n).hom c) =
        (f.f n).hom ((K.iCycles n).hom c) := by
      rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i]
    change (K'.iCycles n).hom ((HomologicalComplex.cyclesMap f n).hom c) ∈ F' (i + k) n
    rw [h1]
    exact hf i n _ hc
  · rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality]

end HomologicalComplex.Hom.IsFilteredOfDegree

namespace FiniteFiltrationTests

open FilteredChainMapTests

universe u

/-- The vector `p` of `ℤ × ℤ` in degree `n` of the test complex. -/
def vec (n : ℤ) (p : ℤ × ℤ) : K.X n := p

theorem vec_ne_zero (n : ℤ) : vec n (1, 0) ≠ 0 := fun h =>
  one_ne_zero (congrArg (fun q : K.X n => (q : ℤ × ℤ).1) h)

/-- The example `filtrationC` is the chain `0 = C₂ ⊂ C₁ ⊂ C₀ = K` with both inclusions proper, in
every degree. -/
theorem filtrationC_levels (n : ℤ) :
    filtrationC.F 0 n = ⊤ ∧ filtrationC.F 2 n = ⊥ ∧ filtrationC.F 2 n < filtrationC.F 1 n ∧
      filtrationC.F 1 n < filtrationC.F 0 n := by
  have h0 : filtrationC.F 0 n = ⊤ := by
    ext p
    simp only [Submodule.mem_top, iff_true]
    exact mem_C.2 ⟨fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩
  have h2 : filtrationC.F 2 n = ⊥ := by
    ext p
    simp only [Submodule.mem_bot]
    constructor
    · intro hp
      exact Prod.ext ((mem_C.1 hp).2 le_rfl) ((mem_C.1 hp).1 (by norm_num))
    · rintro rfl
      exact Submodule.zero_mem _
  refine ⟨h0, h2, ?_, ?_⟩
  · rw [h2, bot_lt_iff_ne_bot]
    intro h
    have h1 : vec n (1, 0) ∈ filtrationC.F 1 n :=
      mem_C.2 ⟨fun _ => rfl, fun h => absurd h (by norm_num)⟩
    rw [h, Submodule.mem_bot] at h1
    exact vec_ne_zero n h1
  · rw [h0, lt_top_iff_ne_top]
    intro h
    have h1 : vec n (0, 1) ∈ filtrationC.F 1 n := h ▸ Submodule.mem_top
    exact one_ne_zero ((mem_C.1 h1).1 le_rfl)

/-- The source's form of the data: a finite length filtration has integers `m ≤ n` with
`C_m = C` and `C_n = 0`; below `m` every term is `C` and above `n` every term is `0`, so the
terms `C_i` with `m ≤ i ≤ n` carry all the data. -/
theorem exists_le_and_eq_top_and_eq_bot {R : Type u} [CommRing R]
    {K : CochainComplex (ModuleCat.{u} R) ℤ} (G : K.FiniteFiltration) :
    ∃ m n : ℤ, m ≤ n ∧ (∀ i ≤ m, ∀ k, G.F i k = ⊤) ∧ ∀ i, n ≤ i → ∀ k, G.F i k = ⊥ := by
  obtain ⟨a, ha⟩ := G.exists_eq_top
  obtain ⟨b, hb⟩ := G.exists_eq_bot
  refine ⟨min a b, max a b, le_trans (min_le_left a b) (le_max_left a b), fun i hi k => ?_,
    fun i hi k => ?_⟩
  · exact top_unique (ha k ▸ G.antitone k (hi.trans (min_le_left a b)))
  · exact bot_unique (hb k ▸ G.antitone k ((le_max_right a b).trans hi))

/-- The source's data give a finite length filtration: integers `m ≤ n` and subcomplexes `S i`,
`m ≤ i ≤ n`, with `S (i + 1) ⊆ S i`, `S m = C` and `S n = 0`, are the terms between `m` and `n`
of a finite length filtration. -/
theorem exists_finiteFiltration_of_chain {R : Type u} [CommRing R]
    {K : CochainComplex (ModuleCat.{u} R) ℤ} (m n : ℤ) (hmn : m ≤ n)
    (S : ℤ → (k : ℤ) → Submodule R (K.X k))
    (hS : ∀ i, m ≤ i → i < n → ∀ k, S (i + 1) k ≤ S i k)
    (hd : ∀ i, m ≤ i → i ≤ n → ∀ k l, ∀ x ∈ S i k, (K.d k l).hom x ∈ S i l)
    (hm : ∀ k, S m k = ⊤) (hn : ∀ k, S n k = ⊥) :
    ∃ G : K.FiniteFiltration, ∀ i, m ≤ i → i ≤ n → G.F i = S i := by
  have anti : ∀ k i, m ≤ i → ∀ j, i ≤ j → j ≤ n → S j k ≤ S i k := by
    intro k i hi j hij
    induction j, hij using Int.leInduction with
    | base => exact fun _ => le_rfl
    | succ j hj ih => exact fun h => (hS j (hi.trans hj) (by omega) k).trans (ih (by omega))
  refine ⟨⟨fun i k => S (max m (min i n)) k, fun k i j hij => ?_, fun i k l x hx => ?_,
    ⟨m, fun k => ?_⟩, ⟨n, fun k => ?_⟩⟩, fun i hi hi' => ?_⟩
  · exact anti k _ (le_max_left _ _) _ (max_le_max le_rfl (min_le_min hij le_rfl))
      (max_le hmn (min_le_right _ _))
  · exact hd _ (le_max_left _ _) (max_le hmn (min_le_right _ _)) k l x hx
  · rw [min_eq_left hmn, max_self, hm]
  · rw [min_self, max_eq_right hmn, hn]
  · funext k
    change S (max m (min i n)) k = S i k
    rw [min_eq_left hi', max_eq_right hi]

/-- The terms decrease: on the test complex, which is not zero, the index at which a finite
length filtration is everything lies below the index at which it is zero. -/
theorem top_index_lt_bot_index (G : K.FiniteFiltration) {a b : ℤ} (ha : ∀ n, G.F a n = ⊤)
    (hb : ∀ n, G.F b n = ⊥) : a < b := by
  by_contra h
  have h0 : vec 0 (1, 0) ∈ G.F a 0 := ha 0 ▸ Submodule.mem_top
  have h1 : vec 0 (1, 0) ∈ G.F b 0 := G.antitone 0 (not_lt.1 h) h0
  rw [hb, Submodule.mem_bot] at h1
  exact vec_ne_zero 0 h1

/-- Non-instance: the constant family `C_i = K` is not a finite length filtration of the test
complex: no term is zero. -/
theorem not_exists_finiteFiltration_const_top :
    ¬ ∃ G : K.FiniteFiltration, ∀ i n, G.F i n = ⊤ := by
  rintro ⟨G, hG⟩
  obtain ⟨b, hb⟩ := G.exists_eq_bot
  have h1 : vec 0 (1, 0) ∈ G.F b 0 := hG b 0 ▸ Submodule.mem_top
  rw [hb, Submodule.mem_bot] at h1
  exact vec_ne_zero 0 h1

/-- The chain `0 = D₂ ⊂ D₁ = 0 × ℤ ⊂ D₀ = ℤ × ℤ` of submodules of `ℤ × ℤ`, with `D_i = 0` above
and `D_i = ℤ × ℤ` below. -/
def D₀ (i : ℤ) : Submodule ℤ (ℤ × ℤ) where
  carrier := {p | (1 ≤ i → p.1 = 0) ∧ (2 ≤ i → p.2 = 0)}
  add_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨fun h => by simp [h1 h, h3 h], fun h => by simp [h2 h, h4 h]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' := by
    rintro c a ⟨h1, h2⟩
    exact ⟨fun h => by simp [h1 h], fun h => by simp [h2 h]⟩

/-- The family of submodules of the test complex that is `D₀` in every degree. -/
def D (i n : ℤ) : Submodule ℤ (K.X n) := D₀ i

/-- Non-instance: the decreasing family `D`, with `D₀ = K` and `D₂ = 0`, is not a finite length
filtration of the test complex: `D₁ = 0 × ℤ` is not a subcomplex, since the differential sends
`(0, 1)` to `(1, 0)`. -/
theorem not_exists_finiteFiltration_D : ¬ ∃ G : K.FiniteFiltration, G.F = D := by
  rintro ⟨G, hG⟩
  have h1 : vec 0 (0, 1) ∈ G.F 1 0 := by
    rw [hG]
    exact ⟨fun _ => rfl, fun h => absurd h (by norm_num)⟩
  have h2 := G.d_mem 1 0 (0 + 1) _ h1
  rw [K_d_succ, hG] at h2
  exact one_ne_zero (h2.1 le_rfl)

/-- Link with the decreasing filtrations of a cochain complex by subcomplexes
(`CochainComplex.DecreasingFiltration`): the finite length filtrations are exactly the
decreasing filtrations with a term that is the whole complex and a term that is zero. -/
theorem exists_finiteFiltration_iff_decreasingFiltration {R : Type u} [CommRing R]
    {K : CochainComplex (ModuleCat.{u} R) ℤ} (S : ℤ → (k : ℤ) → Submodule R (K.X k)) :
    (∃ G : K.FiniteFiltration, G.F = S) ↔
      (∃ D : K.DecreasingFiltration, D.piece = S) ∧ (∃ a, ∀ k, S a k = ⊤) ∧
        ∃ b, ∀ k, S b k = ⊥ := by
  constructor
  · rintro ⟨G, rfl⟩
    exact ⟨⟨⟨⟨G.F, fun i j hij k => G.antitone k hij⟩, G.d_mem⟩, rfl⟩, G.exists_eq_top,
      G.exists_eq_bot⟩
  · rintro ⟨⟨D, rfl⟩, ha, hb⟩
    exact ⟨⟨D.piece, fun k i j hij => D.anti hij k, D.map_d, ha, hb⟩, rfl⟩

/-- Link with the finite length filtrations of complexes of modules of any shape
(`FilteredComplex.FiniteLengthFiltration`): for a cochain complex the families of submodules
`S i n ⊆ Kⁿ` of the two notions are the same. -/
theorem exists_finiteFiltration_iff_finiteLengthFiltration {R : Type u} [CommRing R]
    {K : CochainComplex (ModuleCat.{u} R) ℤ} (S : ℤ → (k : ℤ) → Submodule R (K.X k)) :
    (∃ G : K.FiniteFiltration, G.F = S) ↔
      ∃ C : FilteredComplex.FiniteLengthFiltration K, C.term = S := by
  constructor
  · rintro ⟨G, rfl⟩
    obtain ⟨a, ha⟩ := G.exists_eq_top
    obtain ⟨b, hb⟩ := G.exists_eq_bot
    exact ⟨⟨min a b, b, min_le_right a b, G.F, fun _ _ h k => G.antitone k h,
      fun i k l => Submodule.map_le_iff_le_comap.2 (G.d_mem i k l),
      funext fun k => top_unique (ha k ▸ G.antitone k (min_le_left a b)), funext hb⟩, rfl⟩
  · rintro ⟨C, rfl⟩
    exact ⟨⟨C.term, fun k _ _ h => C.antitone h k,
      fun i k l x hx => C.map_le i k l (Submodule.mem_map_of_mem hx),
      ⟨C.lower, congrFun C.term_lower⟩, ⟨C.upper, congrFun C.term_upper⟩⟩, rfl⟩

end FiniteFiltrationTests

namespace QFiltrationTests

open Khovanov Khovanov.Lee

/-- The diagram of the unknot without crossings: its one resolution is a circle. -/
def circleRes (_ : Empty → Bool) : Set (ℝ × ℝ) := Metric.sphere 0 1

/-- The circle is connected: the resolution has exactly one component. -/
theorem card_circleRes (J : Empty → Bool) :
    Nonempty (ConnectedComponents (circleRes J)) ∧
      Subsingleton (ConnectedComponents (circleRes J)) := by
  have h := isConnected_sphere_plane (0 : ℝ × ℝ) zero_le_one
  obtain ⟨p, hp⟩ := h.nonempty
  refine ⟨⟨ConnectedComponents.mk ⟨p, hp⟩⟩, ⟨fun a b => ?_⟩⟩
  obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe a
  obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe b
  exact mk_eq_mk_of_isPreconnected h.isPreconnected subset_rfl a.2 b.2

/-- The resolution has finitely many components. -/
instance circleFintype (J : Empty → Bool) : Fintype (ConnectedComponents (circleRes J)) :=
  have := (card_circleRes J).2
  Fintype.ofFinite _

variable (S : Type) [CommRing S]

/-- The cube of the unknot without crossings has no edges. -/
def circleEdge (J : Empty → Bool) (x : Empty) (_ : J x = false) :
    CubeModule S circleRes J →ₗ[S] CubeModule S circleRes (Function.update J x true) :=
  x.elim

/-- The cube complex of the unknot without crossings. -/
def circleCube : CubeComplex S circleRes (circleEdge S) where
  isSaddleMap _ x := x.elim
  sign _ x := x.elim
  d_comp_d o i := differential_comp_differential_of_subsingleton S _ _ o i

/-- Lee's cube of the unknot without crossings. -/
def circleLee : LeeCube (circleCube S) where
  edge' _ x := x.elim
  isSaddlePair _ x := x.elim
  d_comp_d o i := differential_comp_differential_of_subsingleton S _ _ o i

/-- The unknot without crossings has no crossing signs. -/
def noSign (x : Empty) : ℤˣ := x.elim

/-- Without crossings the q-grading is the internal grading of the one factor `V`. -/
theorem qGrading_eq (j : ℤ) : qGrading S circleRes noSign 0 j =
    ⨆ J : Vertex Empty (Finset.univ.filter fun x => noSign x = -1).card 0,
      (tensorGrading S _ j).map
        (DirectSum.lof S _ (fun J => CubeModule S circleRes J.1) J) := by
  simp [qGrading]

/-- The vertex of the cube of the unknot without crossings. -/
def vertex : Vertex Empty (Finset.univ.filter fun x => noSign x = -1).card 0 :=
  ⟨fun x => x.elim, by simp⟩

/-- The state `v₊` of the unknot without crossings. -/
def plusState :
    ChainGroup S circleRes ((Finset.univ.filter fun x => noSign x = -1).card) 0 :=
  DirectSum.lof S _ (fun J => CubeModule S circleRes J.1) vertex
    (⨂ₜ[S] _ : ConnectedComponents (circleRes vertex.1), (1 : DualNumber S))

/-- The state `v₊` has q-grading `1`. -/
theorem plusState_mem_qGrading : plusState S ∈ qGrading S circleRes noSign 0 1 := by
  rw [qGrading_eq]
  refine Submodule.mem_iSup_of_mem vertex (Submodule.mem_map_of_mem (Submodule.subset_span
    ⟨fun _ => 1, fun _ => 1, fun _ => ?_, ?_, rfl⟩))
  · simp [grading, Submodule.mem_span_singleton_self]
  · have := (card_circleRes vertex.1).2
    obtain ⟨c⟩ := (card_circleRes vertex.1).1
    exact Fintype.sum_subsingleton _ c

/-- The state `v₊` is not zero. -/
theorem plusState_ne_zero [Nontrivial S] : plusState S ≠ 0 := by
  intro h
  exact tprod_one_ne_zero_of_nontrivial S (ConnectedComponents (circleRes vertex.1))
    (DirectSum.of_injective (β := fun J => CubeModule S circleRes J.1) vertex
      (h.trans (map_zero _).symm))

/-- The q-filtration decreases. -/
theorem qFiltration_antitone {R : Type} [CommRing R] {X : Type} [Fintype X] [DecidableEq X]
    {res : (X → Bool) → Set (ℝ × ℝ)} [∀ J, Fintype (ConnectedComponents (res J))]
    {edge : ∀ J x, J x = false →
      CubeModule R res J →ₗ[R] CubeModule R res (Function.update J x true)}
    {C : CubeComplex R res edge} (L : LeeCube C) (crossingSign : X → ℤˣ) (n : ℤ) :
    Antitone fun i => L.qFiltration crossingSign i n :=
  fun _ _ h => iSup_mono fun _ => iSup_mono' fun hj => ⟨h.trans hj, le_rfl⟩

/-- A homogeneous element of q-grading `j` lies in `C_i` for every `i ≤ j`. -/
theorem qGrading_le_qFiltration {R : Type} [CommRing R] {X : Type} [Fintype X] [DecidableEq X]
    {res : (X → Bool) → Set (ℝ × ℝ)} [∀ J, Fintype (ConnectedComponents (res J))]
    {edge : ∀ J x, J x = false →
      CubeModule R res J →ₗ[R] CubeModule R res (Function.update J x true)}
    {C : CubeComplex R res edge} (L : LeeCube C) (crossingSign : X → ℤˣ) {i j : ℤ} (h : i ≤ j)
    (n : ℤ) : qGrading R res crossingSign n j ≤ L.qFiltration crossingSign i n :=
  le_iSup₂ (f := fun (j : ℤ) (_ : i ≤ j) => qGrading R res crossingSign n j) j h

/-- On one circle there are only the internal degrees `1` and `-1`. -/
theorem tensorGrading_circle_eq_bot (J : Empty → Bool) {j : ℤ} (h1 : j ≠ 1) (h2 : j ≠ -1) :
    tensorGrading S (ConnectedComponents (circleRes J)) j = ⊥ := by
  rw [tensorGrading, Submodule.span_eq_bot]
  rintro _ ⟨w, d, hw, hd, rfl⟩
  have := (card_circleRes J).2
  obtain ⟨c⟩ := (card_circleRes J).1
  rw [Fintype.sum_subsingleton _ c] at hd
  have h0 := hw c
  simp only [grading, hd, h1, h2, if_false, Submodule.mem_bot] at h0
  exact (PiTensorProduct.tprod S).map_coord_zero c h0

/-- Value: on the unknot without crossings `C_i = 0` above the q-grading `1` of `v₊`. -/
theorem circle_qFiltration_eq_bot :
    ∀ i : ℤ, 2 ≤ i → (circleLee ℤ).qFiltration noSign i 0 = ⊥ := by
  intro i hi
  refine le_bot_iff.1 (iSup₂_le fun j hj => ?_)
  rw [qGrading_eq]
  refine iSup_le fun J => ?_
  rw [tensorGrading_circle_eq_bot ℤ J.1 (by omega) (by omega), Submodule.map_bot]
  exact bot_le

/-- Value: on the unknot without crossings `C_i` is everything up to the q-grading `-1` of
`v₋`. -/
theorem circle_qFiltration_eq_top :
    ∀ i : ℤ, i ≤ -1 → (circleLee ℤ).qFiltration noSign i 0 = ⊤ := by
  intro i hi
  refine eq_top_iff.2 ?_
  have h1 : (⊤ : Submodule ℤ (ChainGroup ℤ circleRes
      ((Finset.univ.filter fun x => noSign x = -1).card) 0)) =
      ⨆ J, (⊤ : Submodule ℤ (CubeModule ℤ circleRes J.1)).map
        (DirectSum.lof ℤ _ (fun J => CubeModule ℤ circleRes J.1) J) := by
    simp only [Submodule.map_top]
    exact DFinsupp.iSup_range_lsingle.symm
  refine h1.le.trans (iSup_le fun J => ?_)
  rw [← (Khovanov.tensorGrading_isInternal ℤ _).submodule_iSup_eq_top, Submodule.map_iSup]
  refine iSup_le fun j => ?_
  by_cases hj : j = 1 ∨ j = -1
  · refine le_trans ?_ (qGrading_le_qFiltration (circleLee ℤ) noSign
      (j := j) (by omega) 0)
    rw [qGrading_eq]
    exact le_iSup (fun J' : Vertex Empty _ 0 => (tensorGrading ℤ _ j).map
      (DirectSum.lof ℤ _ (fun J' => CubeModule ℤ circleRes J'.1) J')) J
  · rw [tensorGrading_circle_eq_bot ℤ J.1 (by omega) (by omega), Submodule.map_bot]
    exact bot_le

/-- Value: the middle levels are the part of q-grading `1`, which is not zero. -/
theorem circle_qFiltration_middle :
    ∀ i : ℤ, 0 ≤ i → i ≤ 1 →
      (circleLee ℤ).qFiltration noSign i 0 = qGrading ℤ circleRes noSign 0 1 ∧
        (circleLee ℤ).qFiltration noSign i 0 ≠ ⊥ := by
  intro i h0 h1
  have h : (circleLee ℤ).qFiltration noSign i 0 = qGrading ℤ circleRes noSign 0 1 := by
    refine le_antisymm (iSup₂_le fun j hj => ?_) (qGrading_le_qFiltration _ _ h1 0)
    by_cases e : j = 1
    · exact le_of_eq (by rw [e])
    · rw [qGrading_eq]
      refine iSup_le fun J => ?_
      rw [tensorGrading_circle_eq_bot ℤ J.1 e (by omega), Submodule.map_bot]
      exact bot_le
  refine ⟨h, fun hb => plusState_ne_zero ℤ ?_⟩
  exact (Submodule.eq_bot_iff _).1 (h.symm.trans hb) _ (plusState_mem_qGrading ℤ)

end QFiltrationTests

namespace QFiltrationTests

/-! ### Lee's differential does not lower the q-grading -/

section Subcomplex

open Khovanov Khovanov.Lee

universe u

variable {R : Type u} [CommRing R] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The elements of `A′` of internal degree at least `d`: no `ω` above `-1`, no `1` above `1`. -/
def HasDegreeGE (z : LeeAlgebra R) (d : ℤ) : Prop :=
  (-1 < d → z.im = 0) ∧ (1 < d → z.re = 0)

theorem hasDegreeGE_one : HasDegreeGE (1 : LeeAlgebra R) 1 :=
  ⟨fun _ => rfl, fun h => absurd h (lt_irrefl _)⟩

theorem hasDegreeGE_omega : HasDegreeGE (QuadraticAlgebra.omega : LeeAlgebra R) (-1) :=
  ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (by norm_num)⟩

theorem leeEquiv_apply (v : DualNumber R) : Lee.equiv R v = ⟨v.fst, v.snd⟩ := rfl

/-- The product of `A′` lowers the degree by at most one. -/
theorem HasDegreeGE.mul {z w : LeeAlgebra R} {a b : ℤ} (hz : HasDegreeGE z a)
    (hw : HasDegreeGE w b) : HasDegreeGE (z * w) (a + b - 1) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [QuadraticAlgebra.im_mul]
    rcases le_or_gt a (-1) with ha | ha
    · rw [hw.1 (by omega), hw.2 (by omega)]; simp
    · rcases le_or_gt b (-1) with hb | hb
      · rw [hz.1 (by omega), hz.2 (by omega)]; simp
      · rw [hz.1 ha, hw.1 hb]; simp
  · rw [QuadraticAlgebra.re_mul]
    rcases le_or_gt a 1 with ha | ha
    · rw [hw.1 (by omega), hw.2 (by omega)]; simp
    · rw [hz.1 (by omega), hz.2 ha]; simp

/-- A product of `c` factors lowers the sum of the degrees by at most `c - 1`. -/
theorem hasDegreeGE_prod {α : Type*} (F : Finset α) (z : α → LeeAlgebra R) (d : α → ℤ)
    (hz : ∀ i ∈ F, HasDegreeGE (z i) (d i)) :
    HasDegreeGE (∏ i ∈ F, z i) (∑ i ∈ F, d i - ((F.card : ℤ) - 1)) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using hasDegreeGE_one
  | insert a F ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    convert (hz a (Finset.mem_insert_self a F)).mul
      (ih fun i hi => hz i (Finset.mem_insert_of_mem hi)) using 1
    push_cast
    ring

/-- The span of the tensors of internal degree at least `p`. -/
def degreeGE (R : Type u) [CommRing R] (κ : Type*) [Fintype κ] (p : ℤ) :
    Submodule R (⨂[R] _ : κ, DualNumber R) :=
  ⨆ (q : ℤ) (_ : p ≤ q), tensorGrading R κ q

omit [DecidableEq κ] in
theorem degreeGE_antitone : Antitone fun p => degreeGE R κ p :=
  fun _ _ h => iSup_mono fun _ => iSup_mono' fun hq => ⟨h.trans hq, le_rfl⟩

theorem tprod_equiv_symm_mem_degreeGE (z : κ → LeeAlgebra R) (d : κ → ℤ) {p : ℤ}
    (hz : ∀ k, HasDegreeGE (z k) (d k)) (hp : p ≤ ∑ k, d k) :
    (⨂ₜ[R] k, (Lee.equiv R).symm (z k)) ∈ degreeGE R κ p := by
  classical
  let v : Bool → DualNumber R := fun b => if b then 1 else DualNumber.eps
  let s : Bool → ℤ := fun b => if b then 1 else -1
  let c : κ → Bool → R := fun k b => if b then (z k).re else (z k).im
  have hv : ∀ b, v b ∈ grading R (s b) := by
    intro b
    cases b
    · simpa [v, s] using eps_mem_grading_neg_one R
    · simpa [v, s] using one_mem_grading_one R
  have hsum : (fun k => (Lee.equiv R).symm (z k)) = fun k => ∑ b, c k b • v b := by
    funext k
    rw [Fintype.sum_bool, LinearEquiv.symm_apply_eq]
    ext <;> simp [c, v, leeEquiv_apply]
  rw [hsum, MultilinearMap.map_sum]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [MultilinearMap.map_smul_univ]
  by_cases h : ∀ k, d k ≤ s (r k)
  · exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem
      (hp.trans (Finset.sum_le_sum fun k _ => h k))
      (Submodule.subset_span ⟨_, fun k => s (r k), fun k => hv (r k), rfl, rfl⟩)))
  · push Not at h
    obtain ⟨k, hk⟩ := h
    have h0 : c k (r k) = 0 := by
      cases hr : r k
      · rw [hr] at hk
        exact (hz k).1 hk
      · rw [hr] at hk
        exact (hz k).2 hk
    rw [Finset.prod_eq_zero (Finset.mem_univ k) h0, zero_smul]
    exact Submodule.zero_mem _

theorem hasDegreeGE_monomial (t : ℤˣ) :
    HasDegreeGE (Lee.equiv R (if t = 1 then 1 else DualNumber.eps)) (t : ℤ) := by
  rcases Int.units_eq_one_or t with rfl | rfl
  · simp [HasDegreeGE, leeEquiv_apply]
  · simp [HasDegreeGE, leeEquiv_apply]

/-- Lee's merge along `f : ι → κ` lowers the internal degree by at most `|ι| - |κ|`. -/
theorem map_leeMulAlong_le (f : ι → κ) (p : ℤ) :
    (tensorGrading R ι p).map (Lee.mulAlong f) ≤
      degreeGE R κ (p - Fintype.card ι + Fintype.card κ) := by
  rw [tensorGrading_eq_span_monomials, Submodule.map_span_le]
  rintro _ ⟨s, hs, rfl⟩
  rw [CounitMerge.mulAlong_tprod]
  refine tprod_equiv_symm_mem_degreeGE _ _
    (fun k => hasDegreeGE_prod _ _ (fun i => (s i : ℤ)) fun i _ => hasDegreeGE_monomial (s i))
    (le_of_eq ?_)
  have hcard : ∑ k, (((Finset.univ.filter fun i => f i = k).card : ℕ) : ℤ) =
      Fintype.card ι := by
    rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _),
      Finset.card_univ]
  rw [Finset.sum_sub_distrib, Finset.sum_fiberwise, hs, Finset.sum_sub_distrib, hcard]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

theorem mulSingle_omega_mul_mem_degreeGE (z : κ → LeeAlgebra R) (d : κ → ℤ) {p : ℤ}
    (hz : ∀ k, HasDegreeGE (z k) (d k)) (hp : p ≤ ∑ k, d k) (k₀ : κ) :
    (⨂ₜ[R] k, (Lee.equiv R).symm
      ((Pi.mulSingle k₀ QuadraticAlgebra.omega : κ → LeeAlgebra R) k * z k)) ∈
      degreeGE R κ (p - 2) := by
  refine tprod_equiv_symm_mem_degreeGE _ (fun k => d k - if k = k₀ then 2 else 0) (fun k => ?_) ?_
  · rcases eq_or_ne k k₀ with rfl | h
    · rw [Pi.mulSingle_eq_same, if_pos rfl]
      convert hasDegreeGE_omega.mul (hz k) using 1
      ring
    · simpa [Pi.mulSingle_eq_of_ne h, h] using hz k
  · rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ k₀]
    simp only [Finset.mem_univ, if_true]
    omega

/-- Lee's split along `f`, `σ` lowers the internal degree by at most `|ι| - |κ| + 2`. -/
theorem map_leeComulAlong_le (f : κ → ι) (σ : ι → κ) (p : ℤ) :
    (tensorGrading R ι p).map (Lee.comulAlong f σ) ≤
      degreeGE R κ (p - Fintype.card ι + Fintype.card κ - 2) := by
  rw [tensorGrading_eq_span_monomials, Submodule.map_span_le]
  rintro _ ⟨s, hs, rfl⟩
  let z : κ → LeeAlgebra R := fun k => ∏ i ∈ Finset.univ.filter (fun i => σ i = k),
    Lee.equiv R (if s i = 1 then 1 else DualNumber.eps)
  let d : κ → ℤ := fun k => ∑ i ∈ Finset.univ.filter (fun i => σ i = k), (s i : ℤ) -
    (((Finset.univ.filter fun i => σ i = k).card : ℤ) - 1)
  have hz : ∀ k, HasDegreeGE (z k) (d k) := fun k =>
    hasDegreeGE_prod _ _ (fun i => (s i : ℤ)) fun i _ => hasDegreeGE_monomial (s i)
  have hd : p - Fintype.card ι + Fintype.card κ ≤ ∑ k, d k := by
    have hcard : ∑ k, (((Finset.univ.filter fun i => σ i = k).card : ℕ) : ℤ) =
        Fintype.card ι := by
      rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _),
        Finset.card_univ]
    simp only [d]
    rw [Finset.sum_sub_distrib, Finset.sum_fiberwise, hs, Finset.sum_sub_distrib, hcard]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact le_of_eq (by ring)
  rw [Lee.comulAlong, LinearMap.comp_apply, CounitMerge.mulAlong_tprod]
  simp only [LinearEquiv.arrowCongr_apply, LinearEquiv.symm_symm, PiTensorProduct.congr_tprod,
    LinearEquiv.apply_symm_apply, map_sum, LinearMap.sum_apply, map_add,
    TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, AlgHom.toLinearMap_apply,
    LinearMap.add_apply, PiTensorProduct.singleAlgHom_apply, PiTensorProduct.mul_tprod_tprod,
    MonoidHom.mulSingle_apply, Pi.mulSingle_one, one_mul, mul_one,
    PiTensorProduct.congr_symm_tprod, Pi.mul_apply]
  exact Submodule.sum_mem _ fun k _ => Submodule.add_mem _
    (mulSingle_omega_mul_mem_degreeGE z d hz hd k)
    (mulSingle_omega_mul_mem_degreeGE z d hz hd (σ (f k)))

/-- The product of the constant coefficients of the factors. -/
def constCoeff (R : Type u) [CommRing R] (κ : Type*) [Fintype κ] :
    (⨂[R] _ : κ, DualNumber R) →ₗ[R] R :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra R κ R).compLinearMap
    fun _ => (TrivSqZeroExt.fstHom R R R).toLinearMap)

omit [DecidableEq κ] in
theorem constCoeff_tprod (v : κ → DualNumber R) :
    constCoeff R κ (⨂ₜ[R] k, v k) = ∏ k, (v k).fst := by
  simp [constCoeff, PiTensorProduct.lift.tprod]

omit [DecidableEq κ] in
theorem constCoeff_mul (x y : ⨂[R] _ : κ, DualNumber R) :
    constCoeff R κ (PiTensorProduct.mul x y) = constCoeff R κ x * constCoeff R κ y := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod t w =>
      simp only [map_smul, LinearMap.smul_apply, PiTensorProduct.mul_tprod_tprod,
        constCoeff_tprod, smul_eq_mul, Pi.mul_apply, TrivSqZeroExt.fst_mul,
        Finset.prod_mul_distrib]
      ring
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, mul_add]
  | add a b ha hb => rw [map_add, LinearMap.add_apply, map_add, map_add, ha, hb, add_mul]

/-- Khovanov's split has no constant term: a merge is no split. -/
theorem constCoeff_comulAlong (f : κ → ι) (σ : ι → κ) (w : ⨂[R] _ : ι, DualNumber R) :
    constCoeff R κ (Khovanov.comulAlong R f σ w) = 0 := by
  rw [Khovanov.comulAlong, LinearMap.comp_apply, constCoeff_mul]
  refine mul_eq_zero_of_left ?_ _
  rw [map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h0 : ∀ k₀ : κ, constCoeff R κ (PiTensorProduct.singleAlgHom (R := R)
      (A := fun _ : κ => DualNumber R) k₀ DualNumber.eps) = 0 := by
    intro k₀
    rw [PiTensorProduct.singleAlgHom_apply, constCoeff_tprod]
    exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp)
  rw [Khovanov.comul_one, map_add, map_add, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
  simp only [LinearMap.compl₁₂_apply, AlgHom.toLinearMap_apply, constCoeff_mul, h0, mul_zero,
    zero_mul, add_zero]

theorem constCoeff_mulAlong_one (f : ι → κ) :
    constCoeff R κ (Khovanov.mulAlong R f (⨂ₜ[R] _ : ι, (1 : DualNumber R))) = 1 := by
  rw [mulAlong_tprod_w, constCoeff_tprod]
  simp

variable {X : Type u} [Fintype X] [DecidableEq X] {res : (X → Bool) → Set (ℝ × ℝ)}
  [∀ J, Fintype (ConnectedComponents (res J))] {edge : ∀ J x, J x = false →
    CubeModule R res J →ₗ[R] CubeModule R res (Function.update J x true)}
  {C : CubeComplex R res edge}

/-- Each edge map of a Lee cube sends internal degree `p` to degrees `≥ p - 1`. -/
theorem map_edge'_le (L : LeeCube C) (J : X → Bool) (x : X) (h : J x = false) (p : ℤ) :
    (tensorGrading R (ConnectedComponents (res J)) p).map (L.edge' J x h) ≤
      degreeGE R (ConnectedComponents (res (Function.update J x true))) (p - 1) := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · rintro y -
    have := Module.subsingleton R (CubeModule R res (Function.update J x true))
    rw [Subsingleton.elim y 0]
    exact Submodule.zero_mem _
  rcases C.isSaddleMap J x h with ⟨f₀, -, hc, he₀⟩ | ⟨f₀, σ₀, -, hc, -⟩ <;>
    rcases L.isSaddlePair J x h with ⟨f, -, he'⟩ | ⟨f, σ, he, he'⟩
  · rw [he']
    exact (map_leeMulAlong_le f p).trans (degreeGE_antitone (by omega))
  · exfalso
    have h1 := constCoeff_mulAlong_one (R := R) f₀
    rw [← he₀, he, constCoeff_comulAlong] at h1
    exact zero_ne_one h1
  · rw [he']
    exact (map_leeMulAlong_le f p).trans (degreeGE_antitone (by omega))
  · rw [he']
    exact (map_leeComulAlong_le f σ p).trans (degreeGE_antitone (by omega))

/-- Lee's differential sends q-grading `j` into the q-gradings `≥ j`. -/
theorem map_differential_qGrading_le (L : LeeCube C) (crossingSign : X → ℤˣ) {i j : ℤ}
    (hj : i ≤ j) (n : ℤ) :
    (qGrading R res crossingSign n j).map (differential R L.edge' C.sign
        (Finset.univ.filter fun x => crossingSign x = -1).card n) ≤
      ⨆ (q : ℤ) (_ : i ≤ q), qGrading R res crossingSign (n + 1) q := by
  rw [Submodule.map_le_iff_le_comap]
  refine iSup_le fun J => ?_
  rintro _ ⟨w, hw, rfl⟩
  rw [Submodule.mem_comap, differential_lof]
  refine Submodule.sum_mem _ fun x _ => ?_
  split_ifs with h
  swap
  · exact Submodule.zero_mem _
  rw [← Int.cast_smul_eq_zsmul R]
  refine Submodule.smul_mem _ _ ?_
  have hw' := map_edge'_le L J.1 x h _ (Submodule.mem_map_of_mem hw)
  refine (?_ : degreeGE R _ _ ≤ Submodule.comap (DirectSum.lof R _
    (fun J' : Vertex X (Finset.univ.filter fun x => crossingSign x = -1).card (n + 1) =>
      CubeModule R res J'.1) ⟨Function.update J.1 x true, card_update_sub J h⟩)
    (⨆ (q : ℤ) (_ : i ≤ q), qGrading R res crossingSign (n + 1) q)) hw'
  refine iSup₂_le fun q hq => ?_
  rw [← Submodule.map_le_iff_le_comap]
  refine le_trans ?_ (le_iSup₂ (f := fun (j : ℤ) (_ : i ≤ j) =>
    qGrading R res crossingSign (n + 1) j)
    (q + (n + 1 + (Finset.univ.filter fun x => crossingSign x = 1).card -
      (Finset.univ.filter fun x => crossingSign x = -1).card)) (by omega))
  refine le_trans (le_of_eq ?_) (le_iSup _ (⟨Function.update J.1 x true, card_update_sub J h⟩ :
    Vertex X (Finset.univ.filter fun x => crossingSign x = -1).card (n + 1)))
  rw [add_neg_cancel_right]

/-- `d′(C_i) ⊆ C_i`. -/
theorem d_mem_qFiltration (L : LeeCube C) (crossingSign : X → ℤˣ) (i n m : ℤ)
    (y : (L.orientedComplex crossingSign).X n) (hy : y ∈ L.qFiltration crossingSign i n) :
    ((L.orientedComplex crossingSign).d n m).hom y ∈ L.qFiltration crossingSign i m := by
  by_cases hnm : n + 1 = m
  swap
  · rw [(L.orientedComplex crossingSign).shape n m hnm]
    exact Submodule.zero_mem _
  subst hnm
  have hd : ((L.orientedComplex crossingSign).d n (n + 1)).hom =
      differential R L.edge' C.sign (Finset.univ.filter fun x => crossingSign x = -1).card n := by
    simp [LeeCube.orientedComplex]
    rfl
  rw [hd]
  exact (Submodule.map_le_iff_le_comap.1 ((Submodule.map_iSup _ _).trans_le (iSup_le fun j =>
    (Submodule.map_iSup _ _).trans_le (iSup_le fun hj =>
      map_differential_qGrading_le L crossingSign hj n)))) hy

/-- The q-gradings of a cube lie between fixed bounds. -/
theorem exists_bound (L : LeeCube C) (crossingSign : X → ℤˣ) :
    ∃ M : ℤ, (∀ n, L.qFiltration crossingSign (-M) n = ⊤) ∧
      ∀ n, L.qFiltration crossingSign (M + 1) n = ⊥ := by
  let T : ℕ := ∑ J : X → Bool, Fintype.card (ConnectedComponents (res J))
  have hT : ∀ J : X → Bool, (Fintype.card (ConnectedComponents (res J)) : ℤ) ≤ T := fun J =>
    Nat.cast_le.2 (Finset.single_le_sum (f := fun J => Fintype.card (ConnectedComponents (res J)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ J))
  have hdeg : ∀ (J : X → Bool) (p : ℤ), p < -(T : ℤ) ∨ (T : ℤ) < p →
      tensorGrading R (ConnectedComponents (res J)) p = ⊥ := by
    intro J p hp
    rw [tensorGrading_eq_span_monomials, Submodule.span_eq_bot]
    rintro _ ⟨s, hs, -⟩
    exfalso
    have hb : ∀ c, |(s c : ℤ)| ≤ 1 := fun c => le_of_eq (Int.isUnit_iff_abs_eq.1 (s c).isUnit)
    have := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun c _ => hb c)
      (s := (Finset.univ : Finset (ConnectedComponents (res J)))))
    rw [hs, Finset.sum_const, Finset.card_univ, nsmul_one] at this
    have := hT J
    have := abs_le.1 ‹|p| ≤ _›
    omega
  have hn : ∀ (n : ℤ), ∀ J : Vertex X (Finset.univ.filter fun x => crossingSign x = -1).card n,
      -(Fintype.card X : ℤ) ≤ n ∧ n ≤ Fintype.card X := by
    intro n J
    have h1 := J.2
    have h2 := Finset.card_le_univ (Finset.univ.filter fun x => J.1 x = true)
    have h3 := Finset.card_le_univ (Finset.univ.filter fun x => crossingSign x = -1)
    omega
  have hpos := Finset.card_le_univ (Finset.univ.filter fun x => crossingSign x = 1)
  have hneg := Finset.card_le_univ (Finset.univ.filter fun x => crossingSign x = -1)
  refine ⟨T + 3 * Fintype.card X, fun n => ?_, fun n => ?_⟩
  · refine eq_top_iff.2 ?_
    have h1 : (⊤ : Submodule R (ChainGroup R res
        ((Finset.univ.filter fun x => crossingSign x = -1).card) n)) =
        ⨆ J : Vertex X (Finset.univ.filter fun x => crossingSign x = -1).card n,
          (⊤ : Submodule R (CubeModule R res J.1)).map
          (DirectSum.lof R _ (fun J => CubeModule R res J.1) J) := by
      simp only [Submodule.map_top]
      exact DFinsupp.iSup_range_lsingle.symm
    refine h1.le.trans (iSup_le fun J => ?_)
    have := hn n J
    rw [← (Khovanov.tensorGrading_isInternal R _).submodule_iSup_eq_top, Submodule.map_iSup]
    refine iSup_le fun p => ?_
    by_cases hp : p < -(T : ℤ) ∨ (T : ℤ) < p
    · rw [hdeg J.1 p hp, Submodule.map_bot]
      exact bot_le
    refine le_trans ?_ (le_iSup₂ (f := fun (j : ℤ) (_ : _ ≤ j) =>
      qGrading R res crossingSign n j) (p + (n + (Finset.univ.filter fun x =>
        crossingSign x = 1).card - (Finset.univ.filter fun x => crossingSign x = -1).card))
      (by push Not at hp; omega))
    refine le_trans (le_of_eq ?_) (le_iSup _ J)
    rw [add_neg_cancel_right]
  · refine le_bot_iff.1 (iSup₂_le fun j hj => iSup_le fun J => ?_)
    have := hn n J
    rw [hdeg J.1 _ (Or.inr (by omega)), Submodule.map_bot]
    exact le_rfl

/-- The q-filtration is a finite length filtration of Lee's complex by subcomplexes, for every
cube and labelling of the crossings. -/
theorem exists_finiteFiltration_qFiltration (L : LeeCube C) (crossingSign : X → ℤˣ) :
    ∃ F : (L.orientedComplex crossingSign).FiniteFiltration,
      F.F = L.qFiltration crossingSign := by
  obtain ⟨M, htop, hbot⟩ := exists_bound L crossingSign
  exact ⟨⟨L.qFiltration crossingSign,
    fun n _ _ h => iSup_mono fun _ => iSup_mono' fun hj => ⟨h.trans hj, le_rfl⟩,
    d_mem_qFiltration L crossingSign, ⟨-M, htop⟩, ⟨M + 1, hbot⟩⟩, rfl⟩

/-- The source's setting: the Lee complex of an oriented diagram with its crossing signs. -/
theorem exists_finiteFiltration_diagram (D : PlaneDiagram) {S : Type} [CommRing S]
    (Q : D.KhovanovCube S) (L : LeeCube Q.cubeComplex) :
    ∃ F : (L.orientedComplex D.crossingUnit).FiniteFiltration,
      F.F = L.qFiltration D.crossingUnit :=
  exists_finiteFiltration_qFiltration L D.crossingUnit

end Subcomplex

/-! ### One negative crossing -/

section Kink

open Khovanov Khovanov.Lee Khovanov.Lee.Sanity

/-- The crossing of the kink is negative. -/
def negSign (_ : Unit) : ℤˣ := -1

/-- The `0`-smoothing of the kink, in degree `-1`. -/
def kinkBottom : Vertex Unit (Finset.univ.filter fun x => negSign x = -1).card (-1) :=
  ⟨fun _ => false, by simp [negSign]⟩

/-- The `1`-smoothing of the kink, in degree `0`. -/
def kinkTop : Vertex Unit (Finset.univ.filter fun x => negSign x = -1).card (-1 + 1) :=
  ⟨fun _ => true, by simp [negSign]⟩

/-- The state `v₋` of the one circle of the `0`-smoothing. -/
def minusState :
    ChainGroup ℚ kinkRes (Finset.univ.filter fun x => negSign x = -1).card (-1) :=
  DirectSum.lof ℚ _ (fun J => CubeModule ℚ kinkRes J.1) kinkBottom
    (⨂ₜ[ℚ] _, DualNumber.eps)

/-- The other circle of the `1`-smoothing. -/
def kinkRight : ConnectedComponents (kinkRes kinkTop.1) := rightCircle fun _ => !kinkTop.1 ()

/-- The two circles of the `1`-smoothing: the left one and one other. -/
theorem eq_left_or_right (c : ConnectedComponents (kinkRes kinkTop.1)) :
    c = kinkLeft kinkTop.1 ∨ c = kinkRight :=
  eq_leftCircle_or_eq_rightCircle (J := fun _ => !kinkTop.1 ()) rfl c

theorem right_ne_left :
    kinkRight ≠ kinkLeft kinkTop.1 :=
  (leftCircle_ne_rightCircle (J := fun _ => !kinkTop.1 ()) rfl).symm

open Classical in
/-- `Δ′(v₋) = v₋ ⊗ v₋ + v₊ ⊗ v₊`. -/
theorem comulAlong_minus :
    Lee.comulAlong (fun _ : ConnectedComponents (kinkRes kinkTop.1) => kinkLeft kinkBottom.1)
        (fun _ => kinkLeft kinkTop.1) (⨂ₜ[ℚ] _, (DualNumber.eps : DualNumber ℚ)) =
      (⨂ₜ[ℚ] _, (DualNumber.eps : DualNumber ℚ)) + ⨂ₜ[ℚ] _, (1 : DualNumber ℚ) := by
  classical
  have hfib : ∀ k : ConnectedComponents (kinkRes kinkTop.1),
      (Finset.univ.filter fun k' : ConnectedComponents (kinkRes kinkTop.1) =>
        kinkLeft kinkTop.1 ≠ k') = {kinkRight} := fun _ => by
    ext c
    rcases eq_left_or_right c with rfl | rfl
    · simp [Ne.symm right_ne_left]
    · simp [eq_comm, right_ne_left]
  have hbot : ∀ c : ConnectedComponents (kinkRes kinkBottom.1), c = kinkLeft kinkBottom.1 :=
    eq_leftCircle (J := fun _ => !kinkBottom.1 ()) rfl
  have huniv : (Finset.univ : Finset (ConnectedComponents (kinkRes kinkBottom.1))) =
      {kinkLeft kinkBottom.1} := by
    ext c
    simp [hbot c]
  rw [Lee.comulAlong, LinearMap.comp_apply, CounitMerge.mulAlong_tprod]
  simp only [LinearEquiv.arrowCongr_apply, LinearEquiv.symm_symm, PiTensorProduct.congr_tprod,
    LinearEquiv.apply_symm_apply, hfib (kinkLeft kinkTop.1),
    Finset.sum_singleton, map_add,
    TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, AlgHom.toLinearMap_apply,
    LinearMap.add_apply, PiTensorProduct.singleAlgHom_apply, PiTensorProduct.mul_tprod_tprod,
    MonoidHom.mulSingle_apply, Pi.mulSingle_one, one_mul, mul_one,
    PiTensorProduct.congr_symm_tprod, Pi.mul_apply]
  have hω : Lee.equiv ℚ DualNumber.eps = QuadraticAlgebra.omega := by
    ext <;> simp [leeEquiv_apply]
  have h1 : Lee.equiv ℚ 1 = 1 := by
    ext <;> rfl
  congr 1
  · congr 1
    funext c
    rw [LinearEquiv.symm_apply_eq, hω]
    rcases eq_left_or_right c with rfl | rfl
    · rw [Pi.mulSingle_eq_of_ne right_ne_left.symm, Finset.filter_true_of_mem fun _ _ => rfl,
        huniv, Finset.prod_singleton, one_mul]
    · rw [Pi.mulSingle_eq_same]
      simp [right_ne_left.symm]
  · congr 1
    funext c
    rw [LinearEquiv.symm_apply_eq, h1, hω]
    rcases eq_left_or_right c with rfl | rfl
    · rw [Pi.mulSingle_eq_same, Finset.filter_true_of_mem fun _ _ => rfl, huniv,
        Finset.prod_singleton]
      ext <;> simp <;> rfl
    · rw [Pi.mulSingle_eq_of_ne right_ne_left]
      simp [right_ne_left.symm]

/-- Lee's differential of `v₋` on the kink with edge sign `1`. -/
theorem differential_minusState :
    differential ℚ (kinkLee ℚ 1).edge' (kinkCube ℚ 1).sign
        (Finset.univ.filter fun x => negSign x = -1).card (-1) minusState =
      DirectSum.lof ℚ _ (fun J => CubeModule ℚ kinkRes J.1) kinkTop
        ((⨂ₜ[ℚ] _, (DualNumber.eps : DualNumber ℚ)) + ⨂ₜ[ℚ] _, (1 : DualNumber ℚ)) := by
  classical
  rw [minusState, differential_lof, Fintype.sum_unique,
    dif_pos (show kinkBottom.1 default = false from rfl)]
  refine (one_zsmul _).trans ?_
  exact congrArg (DirectSum.lof ℚ _ (fun J => CubeModule ℚ kinkRes J.1) kinkTop) comulAlong_minus

/-- The product of the `ε`-coefficients of the factors. -/
def epsCoeff (κ : Type) [Fintype κ] : (⨂[ℚ] _ : κ, DualNumber ℚ) →ₗ[ℚ] ℚ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℚ κ ℚ).compLinearMap
    fun _ => TrivSqZeroExt.sndHom ℚ ℚ)

/-- `ε ⊗ ⋯ ⊗ ε` is seen only in the lowest degree, `1 ⊗ ⋯ ⊗ 1` only in the highest. -/
theorem coeff_tensorGrading (κ : Type) [Fintype κ] {p : ℤ} {t : ⨂[ℚ] _ : κ, DualNumber ℚ}
    (ht : t ∈ tensorGrading ℚ κ p) :
    (p ≠ -(Fintype.card κ : ℤ) → epsCoeff κ t = 0) ∧
      (p ≠ Fintype.card κ → constCoeff ℚ κ t = 0) := by
  rw [tensorGrading_eq_span_monomials] at ht
  constructor
  · intro hp
    induction ht using Submodule.span_induction with
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul r x _ hx => rw [map_smul, hx, smul_zero]
    | mem x hx =>
      obtain ⟨s, hs, rfl⟩ := hx
      obtain ⟨i, hi⟩ : ∃ i, s i ≠ -1 := by
        by_contra h
        push Not at h
        refine hp ?_
        simp [← hs, h]
      have h1 : s i = 1 := (Int.units_eq_one_or (s i)).resolve_right hi
      simp only [epsCoeff, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
        MultilinearMap.mkPiAlgebra_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h1])
  · intro hp
    induction ht using Submodule.span_induction with
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul r x _ hx => rw [map_smul, hx, smul_zero]
    | mem x hx =>
      obtain ⟨s, hs, rfl⟩ := hx
      obtain ⟨i, hi⟩ : ∃ i, s i ≠ 1 := by
        by_contra h
        push Not at h
        refine hp ?_
        simp [← hs, h]
      rw [constCoeff_tprod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

open Classical in
/-- An element of q-grading `j` has its component at the vertex `J` in one internal degree. -/
theorem component_mem {X : Type} [Fintype X] [DecidableEq X] {res : (X → Bool) → Set (ℝ × ℝ)}
    [∀ J, Fintype (ConnectedComponents (res J))] (sg : X → ℤˣ) (n j : ℤ)
    (J : Vertex X (Finset.univ.filter fun x => sg x = -1).card n)
    {y : ChainGroup ℚ res (Finset.univ.filter fun x => sg x = -1).card n}
    (hy : y ∈ qGrading ℚ res sg n j) :
    DirectSum.component ℚ _ (fun J => CubeModule ℚ res J.1) J y ∈ tensorGrading ℚ _
      (j + -(n + (Finset.univ.filter fun x => sg x = 1).card -
        (Finset.univ.filter fun x => sg x = -1).card)) := by
  refine (iSup_le fun J' => ?_ : qGrading ℚ res sg n j ≤ (tensorGrading ℚ _
    (j + -(n + (Finset.univ.filter fun x => sg x = 1).card -
      (Finset.univ.filter fun x => sg x = -1).card))).comap
        (DirectSum.component ℚ _ (fun J => CubeModule ℚ res J.1) J)) hy
  rintro _ ⟨w, hw, rfl⟩
  rw [Submodule.mem_comap, DirectSum.component.of]
  split_ifs with h
  · subst h
    exact hw
  · exact Submodule.zero_mem _

/-- Value and non-example: on the unknot with one negative crossing `v₋` has q-grading `-3`; its
image `Δ′(v₋) = v₋ ⊗ v₋ + v₊ ⊗ v₊` is homogeneous of no q-grading (the terms have q-gradings
`-3` and `1`); it lies in `C_{-3}` and, like `v₋`, not in `C_{-2}`. -/
theorem kink_qFiltration :
    minusState ∈ qGrading ℚ kinkRes negSign (-1) (-3) ∧
      minusState ∈ (kinkLee ℚ 1).qFiltration negSign (-3) (-1) ∧
      (∀ j, differential ℚ (kinkLee ℚ 1).edge' (kinkCube ℚ 1).sign
        (Finset.univ.filter fun x => negSign x = -1).card (-1) minusState ∉
          qGrading ℚ kinkRes negSign (-1 + 1) j) ∧
      differential ℚ (kinkLee ℚ 1).edge' (kinkCube ℚ 1).sign
        (Finset.univ.filter fun x => negSign x = -1).card (-1) minusState ∈
          (kinkLee ℚ 1).qFiltration negSign (-3) (-1 + 1) ∧
      differential ℚ (kinkLee ℚ 1).edge' (kinkCube ℚ 1).sign
        (Finset.univ.filter fun x => negSign x = -1).card (-1) minusState ∉
          (kinkLee ℚ 1).qFiltration negSign (-2) (-1 + 1) := by
  classical
  have hp : (Finset.univ.filter fun x => negSign x = 1).card = 0 := by simp [negSign]
  have hn : (Finset.univ.filter fun x => negSign x = -1).card = 1 := by simp [negSign]
  have hc1 : Fintype.card (ConnectedComponents (kinkRes kinkBottom.1)) = 1 :=
    card_of_true (J := fun _ => !kinkBottom.1 ()) rfl
  have hc2 : Fintype.card (ConnectedComponents (kinkRes kinkTop.1)) = 2 :=
    card_of_false (J := fun _ => !kinkTop.1 ()) rfl
  have hv : minusState ∈ qGrading ℚ kinkRes negSign (-1) (-3) := by
    refine Submodule.mem_iSup_of_mem kinkBottom (Submodule.mem_map_of_mem
      (Submodule.subset_span ⟨fun _ => DualNumber.eps, fun _ => -1,
        fun _ => eps_mem_grading_neg_one ℚ, ?_, rfl⟩))
    rw [Finset.sum_const, Finset.card_univ, hc1, hp, hn]
    norm_num
  have hv' : minusState ∈ (kinkLee ℚ 1).qFiltration negSign (-3) (-1) :=
    (le_iSup₂ (f := fun (q : ℤ) (_ : (-3 : ℤ) ≤ q) => qGrading ℚ kinkRes negSign (-1) q)
      (-3) le_rfl) hv
  let t : ⨂[ℚ] _ : ConnectedComponents (kinkRes kinkTop.1), DualNumber ℚ :=
    (⨂ₜ[ℚ] _, (DualNumber.eps : DualNumber ℚ)) + ⨂ₜ[ℚ] _, (1 : DualNumber ℚ)
  have ht : epsCoeff _ t = 1 ∧ constCoeff ℚ _ t = 1 := by
    simp only [t, map_add, epsCoeff, constCoeff, PiTensorProduct.lift.tprod,
      MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
    simp [hc2]
  refine ⟨hv, hv', fun j hj => ?_, ?_, fun h => ?_⟩
  · rw [differential_minusState] at hj
    have hm := component_mem negSign _ j kinkTop hj
    rw [DirectSum.component.lof_self] at hm
    obtain ⟨he, hc⟩ := coeff_tensorGrading _ hm
    rcases eq_or_ne j (-3) with rfl | h
    · exact one_ne_zero (ht.2.symm.trans (hc (by rw [hc2, hp, hn]; norm_num)))
    · exact one_ne_zero (ht.1.symm.trans (he (by rw [hc2, hp, hn]; omega)))
  · exact (Submodule.map_le_iff_le_comap.1
      (map_differential_qGrading_le (kinkLee ℚ 1) negSign le_rfl (-1))) hv
  · rw [differential_minusState] at h
    have hle : (⨆ (q : ℤ) (_ : (-2 : ℤ) ≤ q), qGrading ℚ kinkRes negSign (-1 + 1) q) ≤
        (LinearMap.ker (epsCoeff _)).comap
          (DirectSum.component ℚ _ (fun J => CubeModule ℚ kinkRes J.1) kinkTop) := by
      refine iSup₂_le fun j hj y hy => ?_
      have hm := component_mem negSign _ j kinkTop hy
      rw [Submodule.mem_comap, LinearMap.mem_ker]
      exact (coeff_tensorGrading _ hm).1 (by rw [hc2, hp, hn]; omega)
    have h0 := hle h
    rw [Submodule.mem_comap, LinearMap.mem_ker, DirectSum.component.lof_self] at h0
    exact one_ne_zero (ht.1.symm.trans h0)

/-- Normalisation: on the negative kink `v₋` has homological degree `-1` and
`q = deg + r + n₊ - n₋ = -1 - 1 + 0 - 1 = -3`, so it is not in `C_{-2}`.  Without the homological
degree `r`, or without the writhe `n₊ - n₋`, its grading would be `-2`. -/
theorem kink_minusState_not_mem_qFiltration :
    minusState ∉ (kinkLee ℚ 1).qFiltration negSign (-2) (-1) := by
  classical
  intro h
  have hp : (Finset.univ.filter fun x => negSign x = 1).card = 0 := by simp [negSign]
  have hn : (Finset.univ.filter fun x => negSign x = -1).card = 1 := by simp [negSign]
  have hc1 : Fintype.card (ConnectedComponents (kinkRes kinkBottom.1)) = 1 :=
    card_of_true (J := fun _ => !kinkBottom.1 ()) rfl
  have hle : (⨆ (q : ℤ) (_ : (-2 : ℤ) ≤ q), qGrading ℚ kinkRes negSign (-1) q) ≤
      (LinearMap.ker (epsCoeff _)).comap
        (DirectSum.component ℚ _ (fun J => CubeModule ℚ kinkRes J.1) kinkBottom) := by
    refine iSup₂_le fun j hj y hy => ?_
    rw [Submodule.mem_comap, LinearMap.mem_ker]
    exact (coeff_tensorGrading _ (component_mem negSign _ j kinkBottom hy)).1
      (by rw [hc1, hp, hn]; omega)
  have h0 := hle h
  rw [Submodule.mem_comap, LinearMap.mem_ker, minusState, DirectSum.component.lof_self] at h0
  simp [epsCoeff] at h0

end Kink

section Curl

open Khovanov Khovanov.Lee Khovanov.Lee.Sanity

/-- Value: `d′(v₋ ⊗ v₋) = ± v₊` on the curl, where Khovanov's differential gives zero. With a
positive crossing the source has q-grading `-1` and the image `3`: Lee's differential preserves
the levels, not the grading. -/
theorem curl_differential_eps (S : Type) [CommRing S] (ε : ℤˣ) :
    differential S (curlLee S ε).edge' (curlCube S ε).sign 0 0
        (DirectSum.lof S _ (fun J : Vertex Unit 0 0 => CubeModule S curlRes J.1)
          curlZero (⨂ₜ[S] _c, DualNumber.eps)) =
      (ε : ℤ) • DirectSum.lof S _ (fun J : Vertex Unit 0 (0 + 1) => CubeModule S curlRes J.1)
        curlOne (⨂ₜ[S] _c, 1) := by
  rw [differential_curl_tprod, mul_eps_eps]

end Curl

end QFiltrationTests

end
