import Canon.Lemmas.CobordismProgram.Realization.ChainWeights
import Canon.Lemmas.SSet.RealizationComponents
import Canon.Published2.RealizationNormalForm
import Mathlib.Data.Set.Card

/-!
# Tests for the normal form of a point of the geometric realisation

* Every pair of a simplex and a point of the topological simplex has exactly one normal form.
* A pair with a non-degenerate simplex and an interior point is its own normal form, and the normal
  form does not change under faces and degeneracies.
* The points in normal form correspond to the points of the geometric realisation, Mathlib's
  `SSet.toTop`, and two pairs represent the same point when they have the same normal form.
* The normal form of a vertex of the topological simplex is a vertex of the simplicial set.
-/

namespace Published2.RealizationNormalForm.Sanity

universe u

open CategoryTheory Limits Simplicial Opposite CobordismProgram.Realization

variable {X : SSet.{u}} {a b c n : ℕ}

/-- Points of the topological simplices are pushed forward in steps. -/
theorem map_map (f : ⦋a⦌ ⟶ ⦋b⦌) (g : ⦋b⦌ ⟶ ⦋c⦌) (w : stdSimplex ℝ (Fin (a + 1))) :
    stdSimplex.map g (stdSimplex.map f w) = stdSimplex.map (f ≫ g) w := by
  have h : ((f ≫ g : ⦋a⦌ ⟶ ⦋c⦌) : Fin (a + 1) → Fin (c + 1)) = g ∘ f := rfl
  rw [h, stdSimplex.map_comp_apply]

/-- A surjection sends interior points to interior points. -/
theorem pos_map (f : ⦋a⦌ ⟶ ⦋b⦌) [Epi f] {w : stdSimplex ℝ (Fin (a + 1))} (hw : ∀ i, 0 < w i)
    (j : Fin (b + 1)) : 0 < stdSimplex.map f w j := by
  obtain ⟨i, rfl⟩ := SimplexCategory.epi_iff_surjective.1 ‹Epi f› j
  exact (hw i).trans_le (le_map_apply f w i)

/-- A map of simplices is a surjection followed by an injection. -/
theorem exists_factorisation (f : ⦋a⦌ ⟶ ⦋b⦌) :
    ∃ (m : ℕ) (σ : ⦋a⦌ ⟶ ⦋m⦌) (δ : ⦋m⦌ ⟶ ⦋b⦌), Epi σ ∧ Mono δ ∧ σ ≫ δ = f :=
  ⟨_, factorThruImage f, image.ι f, inferInstanceAs (Epi (factorThruImage f)),
    inferInstanceAs (Mono (image.ι f)), image.fac f⟩

/-- Every pair has a normal form. -/
theorem exists_hasNormalForm (x : X _⦋n⦌) (z : stdSimplex ℝ (Fin (n + 1))) :
    ∃ P, HasNormalForm x z P := by
  obtain ⟨r, β, w, hw, rfl⟩ := exists_positive_face z
  obtain ⟨m, σ', δ, hσ', hδ, h⟩ := exists_factorisation (SimplexCategory.Hom.mk β : ⦋r⦌ ⟶ ⦋n⦌)
  obtain ⟨d, σ, hσ, y, hy⟩ := X.exists_nonDegenerate (X.map δ.op x)
  refine ⟨⟨SSet.N.mk _ y.2, stdSimplex.map σ (stdSimplex.map σ' w), pos_map σ (pos_map σ' hw)⟩,
    m, δ, σ, stdSimplex.map σ' w, hδ, ?_, pos_map σ' hw, hσ, hy, rfl⟩
  rw [map_map, h]
  rfl

/-- A point of the topological simplex is interior in exactly one face. -/
theorem face_unique {δ : ⦋a⦌ ⟶ ⦋n⦌} {δ' : ⦋b⦌ ⟶ ⦋n⦌} (hδ : Mono δ) (hδ' : Mono δ')
    {w : stdSimplex ℝ (Fin (a + 1))} {w' : stdSimplex ℝ (Fin (b + 1))} (hw : ∀ i, 0 < w i)
    (hw' : ∀ i, 0 < w' i) (h : stdSimplex.map δ w = stdSimplex.map δ' w') :
    (⟨a, δ, w⟩ : Σ m, (⦋m⦌ ⟶ ⦋n⦌) × stdSimplex ℝ (Fin (m + 1))) = ⟨b, δ', w'⟩ := by
  have key {m : ℕ} (δ : ⦋m⦌ ⟶ ⦋n⦌) {w : stdSimplex ℝ (Fin (m + 1))} (hw : ∀ i, 0 < w i) :
      Set.range δ = {j | 0 < stdSimplex.map δ w j} := by
    ext j
    refine ⟨?_, fun hj => ?_⟩
    · rintro ⟨i, rfl⟩
      exact (hw i).trans_le (le_map_apply δ w i)
    · by_contra hj'
      exact (ne_of_gt hj) (map_apply_eq_zero _ _ fun i hi => absurd ⟨i, hi⟩ hj')
  have hr : Set.range δ = Set.range δ' := by rw [key δ hw, key δ' hw', h]
  have h1 : Function.Injective δ := SimplexCategory.mono_iff_injective.1 hδ
  have h2 : Function.Injective δ' := SimplexCategory.mono_iff_injective.1 hδ'
  obtain rfl : a = b := by
    have h3 := congrArg Set.ncard hr
    rw [Set.ncard_range_of_injective h1, Set.ncard_range_of_injective h2, Nat.card_fin,
      Nat.card_fin] at h3
    exact Nat.succ_injective h3
  obtain rfl : δ = δ' := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    ((δ.toOrderHom.monotone.strictMono_of_injective h1).range_inj
      (δ'.toOrderHom.monotone.strictMono_of_injective h2) |>.1 hr))
  rw [map_injective h1 h]

/-- The normal form is unique. -/
theorem unique {x : X _⦋n⦌} {z : stdSimplex ℝ (Fin (n + 1))} {P Q : Point X}
    (hP : HasNormalForm x z P) (hQ : HasNormalForm x z Q) : P = Q := by
  obtain ⟨m, δ, σ, w, hδ, hz, hw, hσ, hx, hP⟩ := hP
  obtain ⟨m', δ', σ', w', hδ', hz', hw', hσ', hx', hQ⟩ := hQ
  cases face_unique hδ hδ' hw hw' (hz.trans hz'.symm)
  obtain ⟨⟨⟨y⟩, hy⟩, v, _⟩ := P
  obtain ⟨⟨⟨y'⟩, hy'⟩, v', _⟩ := Q
  obtain rfl := X.unique_nonDegenerate_dim _ σ ⟨y, hy⟩ hx σ' ⟨y', hy'⟩ hx'
  cases X.unique_nonDegenerate_simplex _ σ ⟨y, hy⟩ hx σ' ⟨y', hy'⟩ hx'
  cases X.unique_nonDegenerate_map _ σ ⟨y, hy⟩ hx σ' ⟨y, hy⟩ hx'
  obtain rfl := hP.symm.trans hQ
  rfl

/-- **Every pair has exactly one normal form.** -/
theorem existsUnique_hasNormalForm (x : X _⦋n⦌) (z : stdSimplex ℝ (Fin (n + 1))) :
    ∃! P, HasNormalForm x z P :=
  existsUnique_of_exists_of_unique (exists_hasNormalForm x z) fun _ _ => unique

/-- A pair of a non-degenerate simplex and an interior point is its own normal form. -/
theorem hasNormalForm_self (P : Point X) : HasNormalForm P.simplex.simplex P.point P :=
  ⟨_, 𝟙 _, 𝟙 _, P.point, inferInstance, stdSimplex.map_id_apply _, P.pos, inferInstance, rfl,
    stdSimplex.map_id_apply _⟩

/-- The normal form does not change under faces and degeneracies: a pair `(f^* x, z)` has the same
normal form as the pair `(x, f_* z)`. -/
theorem hasNormalForm_map (f : ⦋a⦌ ⟶ ⦋n⦌) {x : X _⦋n⦌} {z : stdSimplex ℝ (Fin (a + 1))}
    {P : Point X} : HasNormalForm (X.map f.op x) z P ↔ HasNormalForm x (stdSimplex.map f z) P := by
  have key {P : Point X} (h : HasNormalForm x (stdSimplex.map f z) P) :
      HasNormalForm (X.map f.op x) z P := by
    obtain ⟨m, δ, σ, w, hδ, hz, hw, hσ, hx, hP⟩ := h
    obtain ⟨-, r, δ₁, -, w₁, hδ₁, rfl, hw₁, -⟩ := exists_hasNormalForm (X.map f.op x) z
    obtain ⟨m', σ₂, δ₂, hσ₂, hδ₂, h⟩ := exists_factorisation (δ₁ ≫ f)
    rw [map_map, ← h, ← map_map] at hz
    cases face_unique hδ hδ₂ hw (pos_map σ₂ hw₁) hz
    refine ⟨r, δ₁, σ₂ ≫ σ, w₁, hδ₁, rfl, hw₁, epi_comp _ _, ?_, (map_map _ _ _).symm.trans hP⟩
    rw [← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp, ← h, op_comp, op_comp, X.map_comp,
      X.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hx]
  refine ⟨fun h => ?_, key⟩
  obtain ⟨Q, hQ⟩ := exists_hasNormalForm x (stdSimplex.map f z)
  exact unique h (key hQ) ▸ hQ

/-- The normal form depends only on the point of the geometric realisation. -/
theorem exists_normalForm (X : SSet.{u}) : ∃ g : |X| → Point X, ∀ (n : ℕ) (x : X _⦋n⦌)
    (z : stdSimplex ℝ (Fin (n + 1))), HasNormalForm x z (g (SSet.toTopSimplexMap x z)) := by
  -- a map to a space with the indiscrete topology is continuous
  let : TopologicalSpace (Point X) := ⊤
  let F : X ⟶ TopCat.toSSet.obj (TopCat.of (Point X)) :=
    { app := fun n => ↾fun x => (TopCat.toSSetObjEquiv _ _).symm
        ⟨fun z => (exists_hasNormalForm (n := n.unop.len) x z).choose, continuous_top⟩
      naturality := fun n n' f => by
        ext x
        apply (TopCat.toSSetObjEquiv _ _).injective
        ext z
        exact unique (exists_hasNormalForm (n := n'.unop.len) (X.map f x) z).choose_spec
          ((hasNormalForm_map f.unop).2 (exists_hasNormalForm (n := n.unop.len) x _).choose_spec) }
  refine ⟨((sSetTopAdj.homEquiv X (TopCat.of (Point X))).symm F).hom, fun n x z => ?_⟩
  have h := sSetTopAdj.homEquiv_unit (f := (sSetTopAdj.homEquiv X _).symm F)
  rw [Equiv.apply_symm_apply] at h
  have h1 := congrArg (fun φ : X ⟶ _ => TopCat.toSSetObjEquiv _ _ (φ.app (op ⦋n⦌) x) z) h
  exact h1 ▸ (exists_hasNormalForm x z).choose_spec

/-- A pair and its normal form represent the same point of the geometric realisation. -/
theorem toTopSimplexMap_eq {x : X _⦋n⦌} {z : stdSimplex ℝ (Fin (n + 1))} {P : Point X}
    (h : HasNormalForm x z P) :
    SSet.toTopSimplexMap x z = SSet.toTopSimplexMap P.simplex.simplex P.point := by
  obtain ⟨m, δ, σ, w, -, rfl, -, -, hx, hP⟩ := h
  rw [← hP, ← SSet.toTopSimplexMap_map, ← SSet.toTopSimplexMap_map, hx]

/-- Two pairs represent the same point of the geometric realisation when they have the same normal
form. -/
theorem toTopSimplexMap_eq_iff {x : X _⦋n⦌} {z : stdSimplex ℝ (Fin (n + 1))} {y : X _⦋a⦌}
    {w : stdSimplex ℝ (Fin (a + 1))} : SSet.toTopSimplexMap x z = SSet.toTopSimplexMap y w ↔
      ∃ P, HasNormalForm x z P ∧ HasNormalForm y w P := by
  obtain ⟨g, hg⟩ := exists_normalForm X
  exact ⟨fun h => ⟨_, hg n x z, h ▸ hg a y w⟩,
    fun ⟨P, h1, h2⟩ => (toTopSimplexMap_eq h1).trans (toTopSimplexMap_eq h2).symm⟩

/-- **The points in normal form are the points of the geometric realisation.** -/
theorem bijective_toTopSimplexMap : Function.Bijective fun P : Point X =>
    (SSet.toTopSimplexMap P.simplex.simplex P.point : |X|) := by
  refine ⟨fun P Q h => ?_, fun p => ?_⟩
  · obtain ⟨R, h1, h2⟩ := toTopSimplexMap_eq_iff.1 h
    exact (unique (hasNormalForm_self P) h1).trans (unique h2 (hasNormalForm_self Q))
  · obtain ⟨n, x, z, rfl⟩ := SSet.exists_toTopSimplexMap_eq p
    obtain ⟨P, hP⟩ := exists_hasNormalForm (n := n.len) x z
    exact ⟨P, (toTopSimplexMap_eq hP).symm⟩

/-- A vertex of the simplicial set, as a point in normal form. -/
noncomputable def vertexPoint (y : X _⦋0⦌) : Point X where
  simplex := SSet.N.mk y (by simp)
  point := stdSimplex.vertex (0 : Fin 1)
  pos := fun j : Fin 1 => one_pos.trans_eq
    (stdSimplex.eq_one_of_unique (stdSimplex.vertex (S := ℝ) (0 : Fin 1)) j).symm

/-- The normal form of a vertex of the topological simplex is the vertex of the simplex. -/
theorem hasNormalForm_vertex (x : X _⦋n⦌) (i : Fin (n + 1)) : HasNormalForm x (stdSimplex.vertex i)
    (vertexPoint (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x)) := by
  have h := (hasNormalForm_map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).1
    (hasNormalForm_self (vertexPoint (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x)))
  exact stdSimplex.map_vertex (S := ℝ) (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) (0 : Fin 1) ▸ h

end Published2.RealizationNormalForm.Sanity
