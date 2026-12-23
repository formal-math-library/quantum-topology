/-
Parts of symmetric monoidal n-fold Segal spaces cut out by properties of cells.
-/
import Canon.Lemmas.CobordismLow.ObjectPart

/-!
# The part of a symmetric monoidal n-fold Segal space on a class of cells

Shapes of cells are multi-indices all whose lengths are at most one, for instance the globular
ones. A class of cells of given shapes at every value, made of whole path components, stable
under the maps of Segal's category, closed under composites in every direction and tested at the
Segal maps spans a symmetric monoidal n-fold Segal space: the points all whose cells of these
shapes lie in the class.

## Main results

* `BraidedDualizability.FramedPart.exists_symmetricMonoidal_componentPart`: parts given at every
  level.
* `BraidedDualizability.FramedPart.exists_symmetricMonoidal_cellPart`: parts given on cells.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat CobordismLow.DualLink

namespace BraidedDualizability.FramedPart

variable {n : ℕ}

/-- A family of unions of components of the levels, stable under the structure maps, that holds a
point as soon as it holds its two halves in a direction or all its images under the Segal maps,
spans a symmetric monoidal n-fold Segal space of component inclusions. -/
theorem exists_symmetricMonoidal_componentPart {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hC : IsSymmetricMonoidal C) (kC : ∀ m K, SSet.KanComplex ((C.obj m).obj K))
    (P : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ), Set (((C.obj m).obj K) _⦋0⦌))
    (hP : ∀ m K x y, SSet.π₀.mk x = SSet.π₀.mk y → x ∈ P m K → y ∈ P m K)
    (hobj : ∀ (m : SegalGamma) {K K' : (Fin n → SimplexCategory)ᵒᵖ} (f : K ⟶ K') x,
      x ∈ P m K → ((C.obj m).map f).app (op ⦋0⦌) x ∈ P m K')
    (hmap : ∀ {m m' : SegalGamma} (g : m ⟶ m') (K : (Fin n → SimplexCategory)ᵒᵖ) x,
      x ∈ P m K → ((C.map g).app K).app (op ⦋0⦌) x ∈ P m' K)
    (hcut : ∀ (m : SegalGamma) (i : Fin n) (k : Fin n → SimplexCategory) (p q : ℕ)
      (z : ((C.obj m).obj (op ((sliceFunctor i k).obj ⦋p + q⦌))) _⦋0⦌),
      ((C.obj m).map ((sliceFunctor i k).map
          (SimplexCategory.subinterval (n := p + q) 0 p (by omega))).op).app (op ⦋0⦌) z ∈
            P m (op ((sliceFunctor i k).obj ⦋p⦌)) →
      ((C.obj m).map ((sliceFunctor i k).map
          (SimplexCategory.subinterval (n := p + q) p q le_rfl)).op).app (op ⦋0⦌) z ∈
            P m (op ((sliceFunctor i k).obj ⦋q⦌)) →
      z ∈ P m _)
    (hsegal : ∀ (m : ℕ) K z,
      (∀ β, ((C.map (SegalGamma.segalMorphism m β)).app K).app (op ⦋0⦌) z ∈ P (1 : ℕ) K) →
        z ∈ P m K) :
    ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (ι : D ⟶ C),
      (∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
        ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ z ∈ P m K) ∧
      (∀ m K, SSet.KanComplex ((D.obj m).obj K)) ∧ IsSymmetricMonoidal D := by
  obtain ⟨D, ι, hι⟩ := exists_hom_componentInclusion C P hP hobj hmap
  have kD : ∀ m K, SSet.KanComplex ((D.obj m).obj K) := fun m K =>
    have := kC m K
    (hι m K).1.kanComplex
  refine ⟨D, ι, hι, kD, fun m => ⟨fun i k => ?_, fun i k l => ?_⟩, fun m K => ?_⟩
  · refine ⟨fun l => kD m _, fun p q => ?_⟩
    have hK : ∀ l, SSet.KanComplex (((C.obj m).slice i k) _⦋l⦌) := fun l => kC m _
    have := hK (p + q)
    have := hK p
    have := hK q
    have := hK 0
    exact IsComponentInclusion.isHomotopyPullback (hι m _).1 (hι m _).1 (hι m _).1 (hι m _).1
      ((ι.app m).naturality _) ((ι.app m).naturality _) ((ι.app m).naturality _)
      ((ι.app m).naturality _)
      (fun z hp hq => ((hι m _).2 z).2
        (hcut m i k p q z (((hι m _).2 _).1 hp) (((hι m _).2 _).1 hq)))
      (((hC.1 m).1 i k).2 p q)
  · have := kC m (op ((freezeFunctor i k).obj (zeroIndex n)))
    have := kC m (op ((freezeFunctor i k).obj l))
    refine (hι m _).1.isWeakEquivalence (hι m _).1 (f := (C.obj m).map
      ((freezeFunctor i k).map (toZero l)).op) ((ι.app m).naturality _)
      (fun z hz => ((hι m _).2 z).2 ?_) ((hC.1 m).2 i k l)
    let s : zeroIndex n ⟶ l := fun j => SimplexCategory.const ⦋0⦌ (l j) 0
    have e : (freezeFunctor i k).map s ≫ (freezeFunctor i k).map (toZero l) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, show s ≫ toZero l = 𝟙 _ from
        hom_zeroIndex_ext _ _, CategoryTheory.Functor.map_id]
    have h := hobj m ((freezeFunctor i k).map s).op _ (((hι m _).2 _).1 hz)
    rwa [← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp, e, op_id,
      CategoryTheory.Functor.map_id] at h
  · have := kC (m : ℕ) K
    have : ∀ _ : Fin m, SSet.KanComplex ((C.obj (1 : ℕ)).obj K) := fun _ => kC _ K
    exact IsComponentInclusion.isWeakEquivalence_pi_lift (hι (m : ℕ) K).1
      (fun _ => (hι (1 : ℕ) K).1)
      (fun β => congrArg (fun t => t.app K) (ι.naturality (SegalGamma.segalMorphism m β)))
      (fun z hz => ((hι _ K).2 z).2 (hsegal m K z fun β => ((hι _ K).2 _).1 (hz β)))
      (hC.2 m K)

/-- A map from a simplex of dimension at most one into a simplex cut at a vertex lies in one of
the two halves or is the long side of a triangle whose short sides do. -/
theorem exists_cut {a : SimplexCategory} (ha : a.len ≤ 1) (p q : ℕ) (x : a ⟶ ⦋p + q⦌) :
    (∃ u, u ≫ SimplexCategory.subinterval (n := p + q) 0 p (by omega) = x) ∨
    (∃ u, u ≫ SimplexCategory.subinterval (n := p + q) p q le_rfl = x) ∨
    ∃ (e : a = ⦋1⦌) (w : ⦋2⦌ ⟶ ⦋p + q⦌) (u₁ : ⦋1⦌ ⟶ ⦋p⦌) (u₂ : ⦋1⦌ ⟶ ⦋q⦌),
      SimplexCategory.δ 1 ≫ w = eqToHom e.symm ≫ x ∧
      u₁ ≫ SimplexCategory.subinterval (n := p + q) 0 p (by omega) = SimplexCategory.δ 2 ≫ w ∧
      u₂ ≫ SimplexCategory.subinterval (n := p + q) p q le_rfl = SimplexCategory.δ 0 ≫ w := by
  obtain ⟨b, rfl⟩ : ∃ b, a = ⦋b⦌ := ⟨a.len, rfl⟩
  rw [SimplexCategory.len_mk] at ha
  let v : Fin (b + 1) → ℕ := fun t => (x.toOrderHom t).val
  have hv : Monotone v := fun s t h => x.toOrderHom.monotone h
  have hlt : ∀ t, v t < p + q + 1 := fun t => (x.toOrderHom t).isLt
  by_cases h₁ : ∀ t, v t ≤ p
  · refine Or.inl ⟨SimplexCategory.Hom.mk ⟨fun t => ⟨v t, Nat.lt_succ_of_le (h₁ t)⟩,
      fun s t h => hv h⟩, ?_⟩
    ext t : 3
    exact Fin.ext (Nat.add_zero _)
  by_cases h₂ : ∀ t, p ≤ v t
  · refine Or.inr (Or.inl ⟨SimplexCategory.Hom.mk ⟨fun t => ⟨v t - p, by
      have := hlt t
      show v t - p < q + 1
      omega⟩, fun s t h => Nat.sub_le_sub_right (hv h) p⟩, ?_⟩)
    ext t : 3
    exact Fin.ext (Nat.sub_add_cancel (h₂ t))
  obtain rfl : b = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ha with rfl | rfl
    · rcases le_total (v 0) p with h | h
      · exact (h₁ fun t => by rwa [Subsingleton.elim (α := Fin 1) t 0]).elim
      · exact (h₂ fun t => by rwa [Subsingleton.elim (α := Fin 1) t 0]).elim
    · rfl
  have h0 : v 0 ≤ p := by
    by_contra h
    exact h₂ fun t => (le_of_not_ge h).trans (hv (Fin.zero_le _))
  have h1 : p ≤ v 1 := by
    by_contra h
    exact h₁ fun t => (hv (Fin.le_last t)).trans (le_of_not_ge h)
  let P : Fin (p + q + 1) := ⟨p, by omega⟩
  refine Or.inr (Or.inr ⟨rfl,
    SimplexCategory.mkOfLeComp (x.toOrderHom 0) P (x.toOrderHom 1) h0 h1,
    SimplexCategory.mkOfLe (n := p) ⟨v 0, Nat.lt_succ_of_le h0⟩ ⟨p, lt_add_one p⟩ h0,
    SimplexCategory.mkOfLe (n := q) 0 ⟨v 1 - p, by have := hlt 1; omega⟩ (Fin.zero_le _),
    ?_, ?_, ?_⟩)
  · rw [eqToHom_refl, Category.id_comp]
    ext t : 3
    fin_cases t <;> rfl
  · ext t : 3
    fin_cases t <;> exact Fin.ext (Nat.add_zero _)
  · ext t : 3
    fin_cases t
    · exact Fin.ext (Nat.zero_add _)
    · exact Fin.ext (Nat.sub_add_cancel h1)

/-- A map of slices from one of dimension at most one into one cut at a vertex lies in one of the
two halves or is the long side of a triangle whose short sides do. -/
theorem exists_slice_cut (i : Fin n) (σ k : Fin n → SimplexCategory) {a : SimplexCategory}
    (ha : a.len ≤ 1) (p q : ℕ)
    (v : (sliceFunctor i σ).obj a ⟶ (sliceFunctor i k).obj ⦋p + q⦌) :
    (∃ u, u ≫ (sliceFunctor i k).map
      (SimplexCategory.subinterval (n := p + q) 0 p (by omega)) = v) ∨
    (∃ u, u ≫ (sliceFunctor i k).map
      (SimplexCategory.subinterval (n := p + q) p q le_rfl) = v) ∨
    ∃ (e : a = ⦋1⦌) (w : (sliceFunctor i σ).obj ⦋2⦌ ⟶ (sliceFunctor i k).obj ⦋p + q⦌)
      (u₁ : (sliceFunctor i σ).obj ⦋1⦌ ⟶ (sliceFunctor i k).obj ⦋p⦌)
      (u₂ : (sliceFunctor i σ).obj ⦋1⦌ ⟶ (sliceFunctor i k).obj ⦋q⦌),
      (sliceFunctor i σ).map (SimplexCategory.δ 1) ≫ w =
        (sliceFunctor i σ).map (eqToHom e.symm) ≫ v ∧
      u₁ ≫ (sliceFunctor i k).map (SimplexCategory.subinterval (n := p + q) 0 p (by omega)) =
        (sliceFunctor i σ).map (SimplexCategory.δ 2) ≫ w ∧
      u₂ ≫ (sliceFunctor i k).map (SimplexCategory.subinterval (n := p + q) p q le_rfl) =
        (sliceFunctor i σ).map (SimplexCategory.δ 0) ≫ w := by
  -- the entry of a slice at the place of the slice, and at the other places
  have self : ∀ G G' : SimplexCategory ⥤ SimplexCategory, G = 𝟭 _ → G' = 𝟭 _ →
      ∀ x : G'.obj a ⟶ G.obj ⦋p + q⦌,
      (∃ u, u ≫ G.map (SimplexCategory.subinterval (n := p + q) 0 p (by omega)) = x) ∨
      (∃ u, u ≫ G.map (SimplexCategory.subinterval (n := p + q) p q le_rfl) = x) ∨
      ∃ (e : a = ⦋1⦌) (w : G'.obj ⦋2⦌ ⟶ G.obj ⦋p + q⦌) (u₁ : G'.obj ⦋1⦌ ⟶ G.obj ⦋p⦌)
        (u₂ : G'.obj ⦋1⦌ ⟶ G.obj ⦋q⦌),
        G'.map (SimplexCategory.δ 1) ≫ w = G'.map (eqToHom e.symm) ≫ x ∧
        u₁ ≫ G.map (SimplexCategory.subinterval (n := p + q) 0 p (by omega)) =
          G'.map (SimplexCategory.δ 2) ≫ w ∧
        u₂ ≫ G.map (SimplexCategory.subinterval (n := p + q) p q le_rfl) =
          G'.map (SimplexCategory.δ 0) ≫ w := by
    rintro _ _ rfl rfl x
    exact exists_cut ha p q x
  have other : ∀ {j}, j ≠ i → ∀ {c c' d d' : SimplexCategory} (f : c ⟶ c') (g : d ⟶ d')
      (x : (sliceFunctor i σ).obj d' j ⟶ (sliceFunctor i k).obj c' j),
      ∃ u : (sliceFunctor i σ).obj d j ⟶ (sliceFunctor i k).obj c j,
        u ≫ (sliceFunctor i k).map f j = (sliceFunctor i σ).map g j ≫ x := by
    intro j hj c c' d d' f g
    have h : ∀ G G' : SimplexCategory ⥤ SimplexCategory,
        G = (Functor.const _).obj (k j) → G' = (Functor.const _).obj (σ j) →
        ∀ x : G'.obj d' ⟶ G.obj c', ∃ u, u ≫ G.map f = G'.map g ≫ x := by
      rintro _ _ rfl rfl x
      exact ⟨x, by simp⟩
    exact h _ _ (if_neg hj) (if_neg hj)
  have extend : ∀ {c c' d d' : SimplexCategory} (f : c ⟶ c') (g : d ⟶ d')
      (x : (sliceFunctor i σ).obj d' ⟶ (sliceFunctor i k).obj c'),
      (∃ u, u ≫ (sliceFunctor i k).map f i = (sliceFunctor i σ).map g i ≫ x i) →
      ∃ u, u ≫ (sliceFunctor i k).map f = (sliceFunctor i σ).map g ≫ x := by
    intro c c' d d' f g x hi
    have hj : ∀ j, ∃ u, u ≫ (sliceFunctor i k).map f j = (sliceFunctor i σ).map g j ≫ x j :=
      fun j => if h : j = i then h ▸ hi else other h f g (x j)
    choose u hu using hj
    exact ⟨u, funext hu⟩
  rcases self _ _ (if_pos rfl) (if_pos rfl) (v i) with
    ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨e, w, u₁, u₂, hw, h₁, h₂⟩
  · obtain ⟨u', hu'⟩ := extend _ (𝟙 a) v ⟨u, hu.trans (by
      rw [CategoryTheory.Functor.map_id]
      exact (Category.id_comp _).symm)⟩
    exact Or.inl ⟨u', hu'.trans (by simp)⟩
  · obtain ⟨u', hu'⟩ := extend _ (𝟙 a) v ⟨u, hu.trans (by
      rw [CategoryTheory.Functor.map_id]
      exact (Category.id_comp _).symm)⟩
    exact Or.inr (Or.inl ⟨u', hu'.trans (by simp)⟩)
  subst e
  have hj : ∀ j, ∃ w' : (sliceFunctor i σ).obj ⦋2⦌ j ⟶ (sliceFunctor i k).obj ⦋p + q⦌ j,
      (sliceFunctor i σ).map (SimplexCategory.δ 1) j ≫ w' = v j ∧
      (∃ u, u ≫ (sliceFunctor i k).map (SimplexCategory.subinterval (n := p + q) 0 p (by omega)) j =
        (sliceFunctor i σ).map (SimplexCategory.δ 2) j ≫ w') ∧
      ∃ u, u ≫ (sliceFunctor i k).map (SimplexCategory.subinterval (n := p + q) p q le_rfl) j =
        (sliceFunctor i σ).map (SimplexCategory.δ 0) j ≫ w' := by
    intro j
    by_cases h : j = i
    · subst h
      exact ⟨w, hw.trans (by
        rw [eqToHom_refl, CategoryTheory.Functor.map_id]
        exact Category.id_comp _),
        ⟨u₁, h₁⟩, ⟨u₂, h₂⟩⟩
    · obtain ⟨w', hw'⟩ := other h (𝟙 ⦋p + q⦌) (SimplexCategory.σ 0) (v j)
      refine ⟨w', ?_, other h _ _ w', other h _ _ w'⟩
      have e := congrArg ((sliceFunctor i σ).map (SimplexCategory.δ (1 : Fin 3)) j ≫ ·) hw'
      simp only [CategoryTheory.Functor.map_id, Pi.id_apply, Category.comp_id,
        ← Category.assoc] at e
      rwa [← Pi.comp_apply, ← Functor.map_comp,
        show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ from
          SimplexCategory.δ_comp_σ_succ,
        CategoryTheory.Functor.map_id, Pi.id_apply, Category.id_comp] at e
  choose w' hw' u₁' u₂' using hj
  choose u₁'' hu₁ using u₁'
  choose u₂'' hu₂ using u₂'
  exact Or.inr (Or.inr ⟨rfl, w', u₁'', u₂'', (funext hw').trans (by simp), funext hu₁,
    funext hu₂⟩)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- The points all whose restrictions to levels of given shapes lie in given sets. -/
def cellPart (S : Set (Fin n → SimplexCategory))
    (Q : ∀ (m : SegalGamma) (σ : Fin n → SimplexCategory),
      Set (((C.obj m).obj (op σ)) _⦋0⦌)) (m : SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) : Set (((C.obj m).obj K) _⦋0⦌) :=
  {z | ∀ σ ∈ S, ∀ v : σ ⟶ K.unop,
    ((C.obj m).map v.op).app (op ⦋0⦌) z ∈ Q m σ}

variable {S : Set (Fin n → SimplexCategory)} {Q : ∀ (m : SegalGamma) (σ : Fin n → SimplexCategory),
  Set (((C.obj m).obj (op σ)) _⦋0⦌)}

/-- Restrictions of points of the part are in the part. -/
theorem map_mem_cellPart {m : SegalGamma} {K K' : (Fin n → SimplexCategory)ᵒᵖ} (f : K ⟶ K')
    {z : ((C.obj m).obj K) _⦋0⦌} (hz : z ∈ cellPart S Q m K) :
    ((C.obj m).map f).app (op ⦋0⦌) z ∈ cellPart S Q m K' := by
  intro σ hσ v
  rw [← NatTrans.comp_app_apply, ← Functor.map_comp]
  exact hz σ hσ (v ≫ f.unop)

/-- A cell of the part is in its set. -/
theorem mem_of_mem_cellPart {m : SegalGamma} {σ : Fin n → SimplexCategory}
    (hσ : σ ∈ S) {z : ((C.obj m).obj (op σ)) _⦋0⦌}
    (hz : z ∈ cellPart S Q m (op σ)) : z ∈ Q m σ := by
  have h := hz σ hσ (𝟙 σ)
  rwa [op_id, CategoryTheory.Functor.map_id] at h

/-- **The symmetric monoidal part on a class of cells.** A class of cells made of whole path
components, stable under the maps of Segal's category, closed under composites in every direction
and tested at the Segal maps spans a symmetric monoidal n-fold Segal space: the points all whose
cells are in the class. Each closure condition may assume that all faces of the cells it starts
from are in the class. -/
theorem exists_symmetricMonoidal_cellPart (hC : IsSymmetricMonoidal C)
    (kC : ∀ m K, SSet.KanComplex ((C.obj m).obj K))
    (hS : ∀ σ ∈ S, ∀ i, (σ i).len ≤ 1)
    (hQ : ∀ m, ∀ σ ∈ S, ∀ x y, SSet.π₀.mk x = SSet.π₀.mk y → x ∈ Q m σ → y ∈ Q m σ)
    (hmap : ∀ {m m' : SegalGamma} (g : m ⟶ m') (σ : Fin n → SimplexCategory),
      σ ∈ S → ∀ z, z ∈ cellPart S Q m (op σ) →
        ((C.map g).app (op σ)).app (op ⦋0⦌) z ∈ Q m' σ)
    (hcomp : ∀ (m : SegalGamma) (i : Fin n) (σ : Fin n → SimplexCategory),
      σ ∈ S → σ i = ⦋1⦌ → ∀ z : ((C.obj m).obj (op ((sliceFunctor i σ).obj ⦋2⦌))) _⦋0⦌,
      ((C.obj m).map ((sliceFunctor i σ).map (SimplexCategory.δ 2)).op).app (op ⦋0⦌) z ∈
        cellPart S Q m _ →
      ((C.obj m).map ((sliceFunctor i σ).map (SimplexCategory.δ 0)).op).app (op ⦋0⦌) z ∈
        cellPart S Q m _ →
      ((C.obj m).map ((sliceFunctor i σ).map (SimplexCategory.δ 1)).op).app (op ⦋0⦌) z ∈
        Q m ((sliceFunctor i σ).obj ⦋1⦌))
    (hsegal : ∀ (m : ℕ) σ, σ ∈ S → ∀ z,
      (∀ β, ((C.map (SegalGamma.segalMorphism m β)).app (op σ)).app (op ⦋0⦌) z ∈
        cellPart S Q (1 : ℕ) (op σ)) → z ∈ Q m σ) :
    ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (ι : D ⟶ C),
      (∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
        ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ z ∈ cellPart S Q m K) ∧
      (∀ m K, SSet.KanComplex ((D.obj m).obj K)) ∧ IsSymmetricMonoidal D := by
  have hnat : ∀ {m m' : SegalGamma} (g : m ⟶ m') {K K' : (Fin n → SimplexCategory)ᵒᵖ}
      (f : K ⟶ K') z, ((C.obj m').map f).app (op ⦋0⦌) (((C.map g).app K).app (op ⦋0⦌) z) =
        ((C.map g).app K').app (op ⦋0⦌) (((C.obj m).map f).app (op ⦋0⦌) z) :=
    fun {m m'} g {K K'} f z =>
      (congrArg (fun t => t.app (op ⦋0⦌) z) ((C.map g).naturality f)).symm
  refine exists_symmetricMonoidal_componentPart hC kC (cellPart S Q)
    (fun m K x y h hx σ hσ v => hQ m σ hσ _ _ ((SSet.mapπ₀_mk _ x).symm.trans
      ((congrArg (SSet.mapπ₀ _) h).trans (SSet.mapπ₀_mk _ y))) (hx σ hσ v))
    (fun _ {_ _} f _ hx => map_mem_cellPart f hx)
    (fun {m m'} g K z hz σ hσ v => ?_) (fun m i k p q z hp hq σ hσ v => ?_)
    (fun m K z hz σ hσ v => hsegal m σ hσ _ fun β => ?_)
  · rw [hnat]
    exact hmap g σ hσ _ (map_mem_cellPart v.op hz)
  · have hs : σ = (sliceFunctor i σ).obj (σ i) := funext fun j => by
      by_cases h : j = i
      · subst h
        show σ j = (if j = j then 𝟭 SimplexCategory
          else (Functor.const SimplexCategory).obj (σ j)).obj (σ j)
        rw [if_pos rfl]
        rfl
      · show σ j = (if j = i then 𝟭 SimplexCategory
          else (Functor.const SimplexCategory).obj (σ j)).obj (σ i)
        rw [if_neg h]
        rfl
    have back : ∀ {τ} (e : σ = τ) (x : ((C.obj m).obj (op τ)) _⦋0⦌), x ∈ Q m τ →
        ((C.obj m).map (eqToHom e).op).app (op ⦋0⦌) x ∈ Q m σ := by
      rintro _ rfl x hx
      rwa [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
    have e : v = eqToHom hs ≫ eqToHom hs.symm ≫ v := by simp
    rw [e, op_comp, Functor.map_comp, NatTrans.comp_app_apply]
    refine back hs _ ?_
    have hlen : (sliceFunctor i σ).obj (σ i) ∈ S := (congrArg (· ∈ S) hs).mp hσ
    generalize (eqToHom hs.symm ≫ v : (sliceFunctor i σ).obj (σ i) ⟶ _) = v'
    revert hlen v'
    clear e back hs
    generalize ha : σ i = a
    intro hlen v'
    rcases exists_slice_cut i σ k (ha ▸ hS σ hσ i) p q v' with
      ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨rfl, w, u₁, u₂, hw, h₁, h₂⟩
    · rw [op_comp, Functor.map_comp, NatTrans.comp_app_apply]
      exact hp _ hlen u
    · rw [op_comp, Functor.map_comp, NatTrans.comp_app_apply]
      exact hq _ hlen u
    · rw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp] at hw
      rw [← hw, op_comp, Functor.map_comp, NatTrans.comp_app_apply]
      refine hcomp m i σ hσ ha _ ?_ ?_
      · rw [← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp, ← h₁, op_comp,
          Functor.map_comp, NatTrans.comp_app_apply]
        exact map_mem_cellPart _ hp
      · rw [← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp, ← h₂, op_comp,
          Functor.map_comp, NatTrans.comp_app_apply]
        exact map_mem_cellPart _ hq
  · rw [← hnat]
    exact map_mem_cellPart v.op (hz β)

end BraidedDualizability.FramedPart
