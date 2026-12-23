import Canon.Lemmas.Links2.LittleDiscs.InfinityOperad
import Canon.Lemmas.Links2.LittleDiscs.Unframed
import Canon.Published2.LittleDiscs.Operad
import Canon.Published2.LittleDiscs.Operators.Sanity

/-!
# Tests for the ∞-operad of little discs

* It is an ∞-operad with one operation without inputs; its edges are the operations and its
  2-simplices the paths between them.
* An operation that puts two discs side by side is commutative up to homotopy in the plane, not on
  the line.
* On the line the operad is that of the little cubes of dimension one, and the reflection acts in
  the same way.
* The isometries act by automorphisms of operads.
* Without frames the category of operators is that of the rectilinear embeddings of the disc.
-/

namespace Published2.LittleDiscsOperadSanity

open CategoryTheory Simplicial Opposite InfinityCat Operad Published2.LittleDiscs
open Published2.LittleDiscsOperatorsSanity (pair joined_pair_plane not_joined_pair_line)

section

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G] [TopologicalSpace G]
  [ContinuousMul G] (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (hρ : Continuous fun p : G × E => ρ p.1 p.2)

/-- The little discs, with any frames, form an ∞-operad. -/
theorem isInfinityOperad : IsInfinityOperad (operad.proj ρ hρ) :=
  isInfinityOperad_proj ρ hρ

/-- There is exactly one operation without inputs. -/
theorem existsUnique_nullary (n : ℕ) : ∃! e : (operad ρ hρ) _⦋1⦌,
    (operad ρ hρ).δ 1 e = operad.vertex ρ hρ 0 ∧ (operad ρ hρ).δ 0 e = operad.vertex ρ hρ n := by
  refine ⟨operad.edge ρ hρ ⟨Fin.elim0, fun i => i.elim0⟩,
    ⟨operad.δ_one_edge _, operad.δ_zero_edge _⟩, ?_⟩
  rintro e ⟨h₁, h₀⟩
  obtain ⟨l, m, c, rfl⟩ := operad.exists_eq_edge e
  obtain rfl := operad.bijective_vertex.1 ((operad.δ_one_edge c).symm.trans h₁)
  obtain rfl := operad.bijective_vertex.1 ((operad.δ_zero_edge c).symm.trans h₀)
  exact congrArg _ (Operation.ext (funext fun i => i.elim0))

/-- The structure map reaches every finite pointed set. -/
theorem exists_proj_eq (n : ℕ) :
    ∃ v : (operad ρ hρ) _⦋0⦌, (operad.proj ρ hρ).app (op ⦋0⦌) v = NFin.pt n :=
  ⟨operad.vertex ρ hρ n, operad.proj_vertex n⟩

/-- The structure map sends the edge of an operation to its map of pointed sets. -/
theorem proj_edge {m n : ℕ} (c : Operation E G (Fin m) (Fin n)) :
    (operad.proj ρ hρ).app (op ⦋1⦌) (operad.edge ρ hρ c) =
      ComposableArrows.mk₁ (C := FinPtd.{0}) (X₀ := .of m) (X₁ := .of n) c.index :=
  operad.proj_edge c

end

/-- The operad has homotopies between different operations. -/
theorem exists_homotopy : ∃ S : (operad 1 (continuous_one_apply ℝ)) _⦋2⦌,
    (∃ v, (operad 1 (continuous_one_apply ℝ)).δ 0 S = (operad 1 (continuous_one_apply ℝ)).σ 0 v) ∧
      (operad 1 (continuous_one_apply ℝ)).δ 1 S ≠ (operad 1 (continuous_one_apply ℝ)).δ 2 S := by
  obtain ⟨X, f, hf, hj⟩ :=
    LittleDiscsOperatorsSanity.exists_joined_ne (continuous_one_apply ℝ)
  obtain ⟨S, h₀, h₁, h₂⟩ := (operad.exists_two_simplex_iff_joined (m := X) (n := X) _ _).2 hj
  refine ⟨S, ⟨operad.vertex 1 (continuous_one_apply ℝ) X, h₀.trans ?_⟩, fun h => hf ?_⟩
  · have h := SSet.σ_naturality_apply (CoherentNerve.ofNerve (UnframedOperators ℝ)) (0 : Fin 1)
      (ComposableArrows.mk₀ X)
    exact (h.symm.trans (congrArg _ (nerve.σ₀_mk₀_eq (C := UnframedOperators ℝ) X))).symm
  · exact (operad.edge_injective (h₁.symm.trans (h.trans h₂))).symm

/-- In the plane an operation that puts two discs side by side is homotopic to the one with the two
discs exchanged. -/
theorem commutative_plane : ∃ S : (operad 1 (continuous_one_apply ℂ)) _⦋2⦌,
    (operad 1 (continuous_one_apply ℂ)).δ 0 S = operad.edge 1 _ (.ofEquiv (.refl (Fin 1))) ∧
    (operad 1 (continuous_one_apply ℂ)).δ 1 S = operad.edge 1 _ (pair (1 / 2) (by norm_num)) ∧
    (operad 1 (continuous_one_apply ℂ)).δ 2 S = operad.edge 1 _ (pair (-(1 / 2)) (by norm_num)) :=
  (operad.exists_two_simplex_iff_joined _ _).2 joined_pair_plane

/-- On the line this fails. -/
theorem not_commutative_line : ¬ ∃ S : (operad 1 (continuous_one_apply ℝ)) _⦋2⦌,
    (operad 1 (continuous_one_apply ℝ)).δ 0 S = operad.edge 1 _ (.ofEquiv (.refl (Fin 1))) ∧
    (operad 1 (continuous_one_apply ℝ)).δ 1 S = operad.edge 1 _ (pair (1 / 2) (by norm_num)) ∧
    (operad 1 (continuous_one_apply ℝ)).δ 2 S = operad.edge 1 _ (pair (-(1 / 2)) (by norm_num)) :=
  fun h => not_joined_pair_line ((operad.exists_two_simplex_iff_joined _ _).1 h)

/-- On the line the operad of little discs is that of little cubes, over the pointed finite sets,
and the reflection acts on both in the same way. -/
theorem line_iso_cubes : ∃ e : operad 1 (continuous_one_apply ℝ) ≅ LittleCubesOperad 1,
    e.hom ≫ LittleCubesOperad.proj 1 = operad.proj 1 (continuous_one_apply ℝ) ∧
      rotateOperad (LinearIsometryEquiv.neg ℝ) ≫ e.hom = e.hom ≫ LittleCubes.conjOperad (-1) 1 :=
  ⟨operadIso, operadIso_hom_proj, rotateOperad_neg⟩

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (φ ψ : E ≃ₗᵢ[ℝ] E)

/-- An isometry moves the centres of the discs. -/
theorem rotate_pair (c : E) (hc : ‖c‖ = 1 / 2) :
    (CoherentNerve.underlying (rotateFunctor φ)).map (X := (2 : ℕ)) (Y := (1 : ℕ)) (pair c hc) =
      pair (φ c) (by rwa [φ.norm_map]) := by
  refine (underlying_rotateFunctor_map φ _).trans (Operation.ext (funext fun i => ?_))
  fin_cases i
  · exact congrArg (fun d => some ((0 : Fin 1), d, ())) (LittleDisk.ext rfl (map_neg φ c))
  · rfl

/-- The functor moves the centres of the discs of an operation. -/
theorem underlying_rotateFunctor {m n : UnframedOperators E} (c : m ⟶ n) :
    (CoherentNerve.underlying (rotateFunctor φ)).map c = Operation.rotate φ c :=
  underlying_rotateFunctor_map φ c

/-- The map of operads moves the edges by the functor. -/
theorem rotateOperad_ofNerve {m n : UnframedOperators E} (c : m ⟶ n) :
    (rotateOperad φ).app (op ⦋1⦌)
        ((CoherentNerve.ofNerve (UnframedOperators E)).app (op ⦋1⦌) (ComposableArrows.mk₁ c)) =
      (CoherentNerve.ofNerve (UnframedOperators E)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((CoherentNerve.underlying (rotateFunctor φ)).map c)) :=
  (rotateOperad_app_edge φ c).trans
    (congrArg (operad.edge 1 (continuous_one_apply E)) (underlying_rotateFunctor_map φ c).symm)

/-- The map of operads sends an operation to the operation moved by the isometry. -/
theorem rotateOperad_edge {m n : ℕ} (c : Operation E Unit (Fin m) (Fin n)) :
    (rotateOperad φ).app _ (operad.edge 1 (continuous_one_apply E) c) =
      operad.edge 1 (continuous_one_apply E) (c.rotate φ) :=
  rotateOperad_app_edge φ (m := m) (n := n) c

/-- The isometries act by maps over the pointed finite sets. -/
theorem rotateOperad_action :
    rotateOperad φ ≫ operad.proj 1 (continuous_one_apply E) = operad.proj 1 _ ∧
      rotateOperad (1 : E ≃ₗᵢ[ℝ] E) = 𝟙 _ ∧
      rotateOperad φ ≫ rotateOperad ψ = rotateOperad (ψ * φ) :=
  ⟨rotateOperad_proj φ, rotateOperad_one, rotateOperad_comp φ ψ⟩

end

/-- Without frames the operations are those of the rectilinear embeddings of the disc: the two
topological categories, of which the ∞-operads of little discs are the homotopy coherent nerves, are
equivalent. -/
theorem exists_equivalence_unframed (n : ℕ) :
    ∃ F : UnframedOperators (EuclideanSpace ℝ (Fin n)) ⥤ Published3.LittleDiscs n,
      F.IsEquivalence ∧ (∀ m : ℕ, (F.obj m).1 = m) ∧
        ∀ X Y, IsHomeomorph fun c : X ⟶ Y => F.map c :=
  exists_equivalence_littleDiscs n

end Published2.LittleDiscsOperadSanity
