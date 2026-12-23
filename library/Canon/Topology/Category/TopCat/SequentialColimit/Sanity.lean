/-
Tests for sequential colimits of topological spaces.
-/
import Canon.Topology.Category.TopCat.SequentialColimit
import Canon.Topology.SequentialColimit.Sanity
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.Topology.Category.TopCat.Limits.Basic

/-!
# Tests for `TopCat.IsSequentialColimit`

* Agreement with Mathlib: `ι` exhibits `Y` as the sequential colimit of the sequence `f` exactly
  when the cocone with legs `ι n` over `Functor.ofSequence f` is a colimit cocone. So the
  sequential colimit exists, and it is unique up to a unique compatible isomorphism.
* Description: every point of the colimit comes from some `X n`; two points have the same image
  exactly when they have the same image in a later `X k`; a subset is open, or closed, exactly
  when its preimage in every `X n` is. Conversely these properties characterize the colimit.
* The inclusion case: for injective `f n` the maps `ι n` are injective with increasing images of
  union `Y`, and `Y` has the topology of the union; this is the notion `Topology.IsSeqUnion`.
* Examples: a sequence of identity maps has colimit the space itself; a sequence of constant
  maps has colimit a point; the real line is the colimit of the intervals `[-n, n]`.
* Non-examples: the indiscrete two-point space is not the colimit of the sequence of identity
  maps of the discrete one; the two-point space is not the colimit of a sequence of points.
-/

namespace TopCat

namespace SequentialColimitSanity

open CategoryTheory Limits

universe u

variable {X : ℕ → TopCat.{u}} (f : ∀ n, X n ⟶ X (n + 1)) {Y : TopCat.{u}} (ι : ∀ n, X n ⟶ Y)

/-- The cocone over the diagram `Functor.ofSequence f` with legs `ι n`. -/
def cocone (hι : ∀ n, f n ≫ ι (n + 1) = ι n) : Cocone (Functor.ofSequence f) where
  pt := Y
  ι := NatTrans.ofSequence (fun n => ι n) fun n => by
    rw [Functor.ofSequence_map_homOfLE_succ]
    exact (hι n).trans (Category.comp_id _).symm

/-- A compatible family of maps out of the sequence is compatible with the composites
`X n ⟶ X k` of the maps `f`. -/
theorem map_comp_eq {Z : TopCat.{u}} (g : ∀ n, X n ⟶ Z) (hg : ∀ n, f n ≫ g (n + 1) = g n)
    {n k : ℕ} (hnk : n ≤ k) : Functor.OfSequence.map f n k hnk ≫ g k = g n := by
  have h := (cocone f g hg).w (homOfLE hnk)
  exact h

/-- Agreement with Mathlib: `ι` exhibits `Y` as the sequential colimit exactly when the cocone
with legs `ι n` over the diagram `Functor.ofSequence f : ℕ ⥤ TopCat` is a colimit cocone. -/
theorem isSequentialColimit_iff_nonempty_isColimit (hι : ∀ n, f n ≫ ι (n + 1) = ι n) :
    IsSequentialColimit f ι ↔ Nonempty (IsColimit (cocone f ι hι)) := by
  constructor
  · rintro ⟨-, h⟩
    have hs (s : Cocone (Functor.ofSequence f)) (n : ℕ) : f n ≫ s.ι.app (n + 1) = s.ι.app n := by
      rw [← Functor.ofSequence_map_homOfLE_succ f n]
      exact s.w _
    exact ⟨{  desc := fun s => (h s.pt (fun n => s.ι.app n) (hs s)).exists.choose
              fac := fun s n => (h s.pt (fun n => s.ι.app n) (hs s)).exists.choose_spec n
              uniq := fun s m hm => (h s.pt (fun n => s.ι.app n) (hs s)).unique hm
                (h s.pt (fun n => s.ι.app n) (hs s)).exists.choose_spec }⟩
  · rintro ⟨hc⟩
    exact ⟨hι, fun Z g hg => ⟨hc.desc (cocone f g hg), fun n => hc.fac (cocone f g hg) n,
      fun h hh => hc.uniq (cocone f g hg) h hh⟩⟩

/-- Existence: the colimit of the diagram `Functor.ofSequence f` in Mathlib's category of
topological spaces, with its coprojections, is a sequential colimit of the sequence. -/
theorem isSequentialColimit_colimit :
    IsSequentialColimit f fun n => colimit.ι (Functor.ofSequence f) n := by
  have hι (n : ℕ) : f n ≫ colimit.ι (Functor.ofSequence f) (n + 1) =
      colimit.ι (Functor.ofSequence f) n := by
    rw [← Functor.ofSequence_map_homOfLE_succ f n]
    exact colimit.w _ _
  refine (isSequentialColimit_iff_nonempty_isColimit f _ hι).mpr ⟨?_⟩
  exact (colimit.isColimit (Functor.ofSequence f)).ofIsoColimit (Cocone.ext (Iso.refl _))

/-- Uniqueness: two sequential colimits of the same sequence are isomorphic by exactly one
isomorphism that is compatible with the maps from the spaces of the sequence. -/
theorem existsUnique_iso {Y' : TopCat.{u}} {ι' : ∀ n, X n ⟶ Y'} (h : IsSequentialColimit f ι)
    (h' : IsSequentialColimit f ι') : ∃! e : Y ≅ Y', ∀ n, ι n ≫ e.hom = ι' n := by
  obtain ⟨a, ha, -⟩ := h.2 Y' ι' h'.1
  obtain ⟨b, hb, -⟩ := h'.2 Y ι h.1
  have hab : a ≫ b = 𝟙 Y := (h.2 Y ι h.1).unique
    (fun n => by rw [← Category.assoc, ha, hb]) (fun n => Category.comp_id _)
  have hba : b ≫ a = 𝟙 Y' := (h'.2 Y' ι' h'.1).unique
    (fun n => by rw [← Category.assoc, hb, ha]) (fun n => Category.comp_id _)
  refine ⟨⟨a, b, hab, hba⟩, ha, fun e he => ?_⟩
  ext1
  exact (h.2 Y' ι' h'.1).unique he ha

/-- Every point of a sequential colimit comes from a point of some space of the sequence. -/
theorem exists_rep (h : IsSequentialColimit f ι) (y : Y) : ∃ (n : ℕ) (x : X n), ι n x = y := by
  obtain ⟨hc⟩ := (isSequentialColimit_iff_nonempty_isColimit f ι h.1).mp h
  exact Concrete.isColimit_exists_rep (Functor.ofSequence f) hc y

/-- Two points of the spaces of the sequence have the same image in the sequential colimit
exactly when they have the same image in some later space of the sequence. -/
theorem ι_eq_ι_iff (h : IsSequentialColimit f ι) {n m : ℕ} (x : X n) (x' : X m) :
    ι n x = ι m x' ↔ ∃ (k : ℕ) (hn : n ≤ k) (hm : m ≤ k),
      Functor.OfSequence.map f n k hn x = Functor.OfSequence.map f m k hm x' := by
  obtain ⟨hc⟩ := (isSequentialColimit_iff_nonempty_isColimit f ι h.1).mp h
  have key := Concrete.isColimit_rep_eq_iff_exists (Functor.ofSequence f) hc x x'
  constructor
  · intro hx
    obtain ⟨k, a, b, hab⟩ := key.mp hx
    exact ⟨k, leOfHom a, leOfHom b, hab⟩
  · rintro ⟨k, hn, hm, hk⟩
    exact key.mpr ⟨k, homOfLE hn, homOfLE hm, hk⟩

/-- A subset of a sequential colimit is open exactly when its preimage in every space of the
sequence is open. -/
theorem isOpen_iff (h : IsSequentialColimit f ι) (U : Set Y) :
    IsOpen U ↔ ∀ n, IsOpen (ι n ⁻¹' U) := by
  obtain ⟨hc⟩ := (isSequentialColimit_iff_nonempty_isColimit f ι h.1).mp h
  exact TopCat.isOpen_iff_of_isColimit _ hc U

/-- A subset of a sequential colimit is closed exactly when its preimage in every space of the
sequence is closed. -/
theorem isClosed_iff (h : IsSequentialColimit f ι) (C : Set Y) :
    IsClosed C ↔ ∀ n, IsClosed (ι n ⁻¹' C) := by
  obtain ⟨hc⟩ := (isSequentialColimit_iff_nonempty_isColimit f ι h.1).mp h
  exact TopCat.isClosed_iff_of_isColimit _ hc C

/-- The concrete description determines the sequential colimit: compatible maps `ι n` that are
jointly surjective, identify two points only if they have the same image in a later space of
the sequence, and detect open sets, exhibit `Y` as the sequential colimit. -/
theorem isSequentialColimit_of_forall (hι : ∀ n, f n ≫ ι (n + 1) = ι n)
    (hsurj : ∀ y : Y, ∃ (n : ℕ) (x : X n), ι n x = y)
    (heq : ∀ (n m : ℕ) (x : X n) (x' : X m), ι n x = ι m x' → ∃ (k : ℕ) (hn : n ≤ k)
      (hm : m ≤ k), Functor.OfSequence.map f n k hn x = Functor.OfSequence.map f m k hm x')
    (hopen : ∀ U : Set Y, (∀ n, IsOpen (ι n ⁻¹' U)) → IsOpen U) : IsSequentialColimit f ι := by
  refine ⟨hι, fun Z g hg => ?_⟩
  choose N r hr using hsurj
  have key (n : ℕ) (x : X n) : g (N (ι n x)) (r (ι n x)) = g n x := by
    obtain ⟨k, hn, hm, hk⟩ := heq _ _ _ _ (hr (ι n x))
    rw [← map_comp_eq f g hg hn, ← map_comp_eq f g hg hm, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, hk]
  have hcont : Continuous fun y : Y => g (N y) (r y) := by
    refine continuous_def.mpr fun U hU => hopen _ fun n => ?_
    have hpre : ι n ⁻¹' ((fun y : Y => g (N y) (r y)) ⁻¹' U) = g n ⁻¹' U := by
      ext x
      simp only [Set.mem_preimage, key]
    rw [hpre]
    exact (g n).hom.continuous.isOpen_preimage U hU
  refine ⟨TopCat.ofHom ⟨fun y => g (N y) (r y), hcont⟩, fun n => ?_, fun h' hh' => ?_⟩
  · ext x
    exact key n x
  · ext y
    have h1 : h' (ι (N y) (r y)) = g (N y) (r y) := by
      rw [← hh' (N y), ConcreteCategory.comp_apply]
    rw [hr y] at h1
    exact h1

/-- The composites `X n ⟶ X k` of injective maps are injective. -/
theorem map_injective (hf : ∀ n, Function.Injective (f n)) {n k : ℕ} (hnk : n ≤ k) :
    Function.Injective (Functor.OfSequence.map f n k hnk) := by
  induction k, hnk using Nat.le_induction with
  | base =>
    rw [Functor.OfSequence.map_id]
    exact fun _ _ h => h
  | succ k hk ih =>
    rw [Functor.OfSequence.map_comp f n k (k + 1) hk (Nat.le_succ k),
      Functor.OfSequence.map_le_succ]
    intro x x' hx
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hx
    exact ih (hf k hx)

/-- If the maps of the sequence are injective, so are the maps to the sequential colimit. -/
theorem ι_injective (h : IsSequentialColimit f ι) (hf : ∀ n, Function.Injective (f n)) (n : ℕ) :
    Function.Injective (ι n) := by
  intro x x' hx
  obtain ⟨k, hn, hm, hk⟩ := (ι_eq_ι_iff f ι h x x').mp hx
  exact map_injective f hf hn hk

/-- The inclusion case: if every map of the sequence is injective, then the maps `ι n` are
injective, their images increase and have union `Y`, and a subset of `Y` is closed exactly when
its intersection with each `X n`, that is its preimage in `X n`, is closed in `X n`. So `Y` is
the union of the `X n` with the topology of the union. -/
theorem union_of_injective (h : IsSequentialColimit f ι) (hf : ∀ n, Function.Injective (f n)) :
    (∀ n, Function.Injective (ι n)) ∧ (∀ n, Set.range (ι n) ⊆ Set.range (ι (n + 1))) ∧
      ⋃ n, Set.range (ι n) = Set.univ ∧ ∀ C : Set Y, IsClosed C ↔ ∀ n, IsClosed (ι n ⁻¹' C) := by
  refine ⟨ι_injective f ι h hf, fun n => ?_, ?_, isClosed_iff f ι h⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨f n x, by rw [← ConcreteCategory.comp_apply, h.1 n]⟩
  · refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨n, x, hx⟩ := exists_rep f ι h y
    exact Set.mem_iUnion.mpr ⟨n, x, hx⟩

/-- Agreement with `Topology.IsSeqUnion`, the sequential colimit along injective maps: a
sequential colimit of a sequence of injective maps is one in that sense. -/
theorem isSeqColimit_of_injective (h : IsSequentialColimit f ι)
    (hf : ∀ n, Function.Injective (f n)) :
    Topology.IsSeqUnion (fun n => X n) (fun n => ι n) where
  injective := ι_injective f ι h hf
  exists_comp n := ⟨f n, (f n).hom.continuous, by
    ext x
    exact congrArg (fun φ : X n ⟶ Y => φ x) (h.1 n)⟩
  exists_eq := exists_rep f ι h
  isOpen_iff := isOpen_iff f ι h

/-- Agreement with `Topology.IsSeqUnion`, conversely: if the maps `ι n` exhibit `Y` as a
sequential colimit in that sense, then there are injective continuous maps
`f n : X n ⟶ X (n + 1)` of which `Y` is the sequential colimit. -/
theorem exists_isSequentialColimit_of_isSeqColimit
    (h : Topology.IsSeqUnion (fun n => X n) (fun n => ι n)) :
    ∃ f : ∀ n, X n ⟶ X (n + 1), (∀ n, Function.Injective (f n)) ∧ IsSequentialColimit f ι := by
  choose u hu huι using h.exists_comp
  have hfι (n : ℕ) : TopCat.ofHom ⟨u n, hu n⟩ ≫ ι (n + 1) = ι n := by
    ext x
    exact congrFun (huι n) x
  refine ⟨fun n => TopCat.ofHom ⟨u n, hu n⟩, fun n => ?_,
    isSequentialColimit_of_forall _ ι hfι h.exists_eq ?_ fun U hU => (h.isOpen_iff U).mpr hU⟩
  · refine Function.Injective.of_comp (f := ι (n + 1)) ?_
    have h1 : ⇑(ι (n + 1)) ∘ ⇑(TopCat.ofHom ⟨u n, hu n⟩ : X n ⟶ X (n + 1)) = ι n := huι n
    rw [h1]
    exact h.injective n
  · intro n m x x' hx
    refine ⟨max n m, le_max_left _ _, le_max_right _ _, h.injective (max n m) ?_⟩
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      map_comp_eq _ ι hfι, map_comp_eq _ ι hfι]
    exact hx

/-- Example: the sequential colimit of the sequence `A → A → A → ⋯` of identity maps is `A`. -/
theorem isSequentialColimit_id (A : TopCat.{u}) :
    IsSequentialColimit (X := fun _ => A) (fun _ => 𝟙 A) (fun _ => 𝟙 A) := by
  refine ⟨fun n => Category.id_comp _, fun Z g hg => ?_⟩
  have h0 (n : ℕ) : g n = g 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [← ih, ← hg n, Category.id_comp]
  exact ⟨g 0, fun n => (Category.id_comp _).trans (h0 n).symm, fun h hh => by
    rw [← hh 0, Category.id_comp]⟩

/-- Example with maps that are not injective: the sequential colimit of the sequence
`A → A → A → ⋯` in which every map is constant with value the point `p` is a point. -/
theorem isSequentialColimit_const (A : TopCat.{u}) (p : A) :
    IsSequentialColimit (X := fun _ => A) (fun _ => TopCat.ofHom (ContinuousMap.const A p))
      (fun _ => TopCat.ofHom (ContinuousMap.const A PUnit.unit) :
        ∀ _ : ℕ, A ⟶ TopCat.of PUnit.{u + 1}) := by
  refine isSequentialColimit_of_forall _ _ (fun n => rfl) (fun y => ⟨0, p, rfl⟩) ?_
    (fun U _ => isOpen_discrete U)
  intro n m x x' _
  have hp (i k : ℕ) (hik : i ≤ k) (z : A) :
      Functor.OfSequence.map (X := fun _ => A) (fun _ => TopCat.ofHom (ContinuousMap.const A p))
        i (k + 1) (Nat.le_succ_of_le hik) z = p := by
    rw [Functor.OfSequence.map_comp _ i k (k + 1) hik (Nat.le_succ k),
      Functor.OfSequence.map_le_succ, ConcreteCategory.comp_apply]
    rfl
  exact ⟨max n m + 1, Nat.le_succ_of_le (le_max_left n m), Nat.le_succ_of_le (le_max_right n m),
    (hp n _ (le_max_left n m) x).trans (hp m _ (le_max_right n m) x').symm⟩

/-- The interval `[-n, n]` of the real line, as a space. -/
abbrev interval (n : ℕ) : TopCat.{0} := TopCat.of (Set.Icc (-(n : ℝ)) n)

/-- The inclusion of `[-n, n]` in `[-(n + 1), n + 1]`. -/
def intervalInclusion (n : ℕ) : interval n ⟶ interval (n + 1) :=
  TopCat.ofHom ⟨Set.inclusion (Set.Icc_subset_Icc (by simp) (by simp)), continuous_inclusion _⟩

/-- The inclusion of `[-n, n]` in the real line. -/
def intervalToReal (n : ℕ) : interval n ⟶ TopCat.of ℝ :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- Example: the real line is the sequential colimit of the intervals `[-n, n]` along the
inclusions, so it is their union with the topology of the union. -/
theorem isSequentialColimit_real : IsSequentialColimit intervalInclusion intervalToReal := by
  have hι (n : ℕ) : intervalInclusion n ≫ intervalToReal (n + 1) = intervalToReal n := rfl
  refine isSequentialColimit_of_forall _ _ hι Topology.isSeqColimit_real_Icc.exists_eq ?_
    fun U hU => (Topology.isSeqColimit_real_Icc.isOpen_iff U).mpr hU
  intro n m x x' hx
  have hval (i k : ℕ) (hik : i ≤ k) (z : interval i) :
      intervalToReal k (Functor.OfSequence.map intervalInclusion i k hik z) =
        intervalToReal i z := by
    rw [← ConcreteCategory.comp_apply, map_comp_eq intervalInclusion intervalToReal hι]
  refine ⟨max n m, le_max_left n m, le_max_right n m, Subtype.ext ?_⟩
  exact (hval n _ (le_max_left n m) x).trans (hx.trans (hval m _ (le_max_right n m) x').symm)

/-- The set `Bool` with the indiscrete topology. -/
def IndiscreteBool : Type := Bool

instance : TopologicalSpace IndiscreteBool := (⊤ : TopologicalSpace Bool)

/-- Non-example: the topology matters. The identity maps from the discrete two-point space to
the indiscrete one are compatible, bijective maps out of the sequence of identity maps of the
discrete two-point space, and they do not exhibit the indiscrete space as its sequential
colimit. -/
theorem not_isSequentialColimit_indiscrete :
    ¬ IsSequentialColimit (X := fun _ => TopCat.of Bool) (fun _ => 𝟙 (TopCat.of Bool))
      (fun _ => TopCat.ofHom (⟨id, continuous_top⟩ : C(Bool, IndiscreteBool))) := by
  intro h
  have h1 := (isOpen_iff _ _ h ({true} : Set Bool)).mpr fun n => isOpen_discrete _
  exact Topology.not_isOpen_top_singleton_true h1

/-- Non-example: the points matter. The maps from the one-point space to the two-point space
with value `true` are compatible maps out of the sequence of identity maps of the point, and
they do not exhibit the two-point space as its sequential colimit. -/
theorem not_isSequentialColimit_bool :
    ¬ IsSequentialColimit (X := fun _ => TopCat.of PUnit.{1}) (fun _ => 𝟙 (TopCat.of PUnit.{1}))
      (fun _ => TopCat.ofHom (ContinuousMap.const PUnit.{1} true)) := by
  intro h
  obtain ⟨n, x, hx⟩ := exists_rep _ _ h false
  exact Bool.noConfusion hx

end SequentialColimitSanity

end TopCat
