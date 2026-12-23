import Canon.Published5.StringLinkTower
import Canon.Clasper.StringLinkCkMonoid.Sanity

/-!
# Tests for the tower of string links modulo `C_l`-equivalence

* The homomorphism of the tower is the only one that carries the `C_l`-class of every string link
  to its `C_k`-class, and such a map exists only if `C_l`-equivalence implies `C_k`-equivalence.
* It is onto, its kernel is the submonoid `L_k(S, n)/C_l`, and the homomorphisms of the tower
  compose to homomorphisms of the tower.  For `k = l` it is the identity.
* In the thickened plane the clasp of two strands is lost on the way from `L/C_0 = L` to `L/C_1`,
  and there is no way back.  On the torus a strand that winds is lost nowhere.
-/

namespace Published5

open Clasper StringLinkClass VerticalStringLink
open scoped Manifold ContDiff

attribute [local instance] fact_finrank_torus fact_finrank_plane

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S] [IsManifold I ∞ S] {n : ℕ}
  {o : Manifold.Orientation I S} {x : Fin n ↪ I.interior S} {j k l : ℕ}

/-- The `C_l`-class of a string link goes to its `C_k`-class. -/
theorem cProjection_mk' (h : cEquiv o x l ≤ cEquiv o x k) (γ : VerticalStringLink I x) :
    cProjection h ((cEquiv o x l).mk' (mk γ)) = (cEquiv o x k).mk' (mk γ) :=
  rfl

/-- A map that carries the `C_l`-class of every string link to its `C_k`-class exists only if
`C_l`-equivalence implies `C_k`-equivalence, and it is the homomorphism of the tower. -/
theorem exists_eq_cProjection {f : (cEquiv o x l).Quotient → (cEquiv o x k).Quotient}
    (hf : ∀ γ : VerticalStringLink I x,
      f ((cEquiv o x l).mk' (mk γ)) = (cEquiv o x k).mk' (mk γ)) :
    ∃ h : cEquiv o x l ≤ cEquiv o x k, f = cProjection h := by
  have hf' : ∀ a : StringLinkClass I x, f ((cEquiv o x l).mk' a) = (cEquiv o x k).mk' a := by
    intro a
    obtain ⟨γ, rfl⟩ := exists_mk_eq a
    exact hf γ
  refine ⟨fun a b hab => (Con.eq _).1 ?_, funext fun q => ?_⟩
  · exact (hf' a).symm.trans ((congrArg f ((Con.eq _).2 hab)).trans (hf' b))
  · obtain ⟨a, rfl⟩ := Con.mk'_surjective q
    exact hf' a

/-- The homomorphisms of the tower are onto. -/
theorem cProjection_surjective (h : cEquiv o x l ≤ cEquiv o x k) :
    Function.Surjective (cProjection h) := fun q => by
  obtain ⟨a, rfl⟩ := Con.mk'_surjective q
  exact ⟨(cEquiv o x l).mk' a, rfl⟩

/-- The kernel of `L(S, n)/C_l → L(S, n)/C_k` is `L_k(S, n)/C_l`. -/
theorem mker_cProjection (h : cEquiv o x l ≤ cEquiv o x k) :
    MonoidHom.mker (cProjection h) = cFiltrationQuot o x k l := by
  ext q
  obtain ⟨a, rfl⟩ := Con.mk'_surjective q
  refine ⟨fun ha => ⟨a, (mk'_eq_one_iff o x).1 ha, rfl⟩, fun ⟨b, hb, e⟩ => ?_⟩
  rw [MonoidHom.mem_mker, ← e]
  exact (mk'_eq_one_iff o x).2 hb

/-- Within one level the homomorphism of the tower is the identity. -/
theorem cProjection_self (h : cEquiv o x k ≤ cEquiv o x k) : cProjection h = MonoidHom.id _ := by
  ext
  rfl

/-- Two homomorphisms of the tower in a row give a homomorphism of the tower. -/
theorem cProjection_comp (h : cEquiv o x l ≤ cEquiv o x k) (h' : cEquiv o x k ≤ cEquiv o x j) :
    (cProjection h').comp (cProjection h) = cProjection (h.trans h') := by
  ext
  rfl

end General

/-- Example: over two points of the plane the homomorphism from `L/C_0 = L` to `L/C_1` is not
one-to-one, because it kills the clasp of the two strands, and there is no homomorphism of the
tower from `L/C_1` to `L/C_0`. -/
theorem exists_not_injective_cProjection :
    ∃ (o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
      (x : Fin 2 ↪ (𝓡 2).interior (EuclideanSpace ℝ (Fin 2)))
      (h : cEquiv o x 0 ≤ cEquiv o x 1), ¬ Function.Injective (cProjection h) ∧
        ¬ cEquiv o x 1 ≤ cEquiv o x 0 := by
  obtain ⟨o, x, a, -, -, h0, h1, -⟩ := exists_clasp_cFiltrationQuot
  have h : cEquiv o x 0 ≤ cEquiv o x 1 := fun a b hab =>
    (cEquiv_zero_iff o x).1 hab ▸ (cEquiv o x 1).refl a
  exact ⟨o, x, h, fun hi => h0 (hi (h1.trans (map_one (cProjection h)).symm)),
    fun h' => h0 ((Con.eq _).2 (h' ((Con.eq _).1 h1)))⟩

/-- Example: on the torus no homomorphism of the tower kills the strand that turns once around the
first circle. -/
theorem cProjection_aroundTorus_ne_one
    {o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)}
    {x : Fin 1 ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle)} {k l : ℕ}
    (h : cEquiv o x l ≤ cEquiv o x k) :
    cProjection h ((cEquiv o x l).mk' (mk (VerticalStringLink.aroundTorus x))) ≠ 1 :=
  mk'_aroundTorus_ne_one o x k

end Published5
