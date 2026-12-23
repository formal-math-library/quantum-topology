import Canon.Lemmas.Links2.Paragroup.Amplitude
import Canon.Published2.Paragroup.BiunitaryConnection.Sanity
import Canon.Published2.Paragroup.ConnectionAlgebra

/-!
# Tests of the large string algebra and of the amplitudes

The large string algebra is spanned by its strings, and the strings of a given length are linearly
independent in it.  The amplitudes between paths with one edge are
the values of the connection, and the amplitudes form a unitary matrix.
-/

namespace Published2.Paragroup.BiunitaryConnection.AlgebraSanity

open Matrix

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {K : StringGraph V} {L : WeightedGraph W} (α : BiunitaryConnection K.toWeightedGraph L)

/-- The large strings run in `L` after their first edge. -/
theorem large_toWeightedGraph : α.large.toWeightedGraph = L :=
  rfl

/-- The first edges of the large strings to a vertex of `L`: one for every vertical edge to it from a
vertex of `K` and every edge from `⋆` to this vertex. -/
theorem card_path_large_zero (c : W) : Fintype.card (α.large.Path 0 c) =
    ∑ a, Nat.card (K.Start a) * Fintype.card (α.Edge a c) := by
  have (a : V) : Finite (K.Start a) :=
    have := K.finite_start
    .of_injective (Sigma.mk a) sigma_mk_injective
  rw [StringGraph.card_path_zero]
  exact (Nat.card_sigma).trans (Finset.sum_congr rfl fun a _ => by
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := α.Edge a c)])

/-- The strings span the large string algebra. -/
theorem span_string : Submodule.span ℂ {x : α.largeAlg | ∃ (n : ℕ) (d : W) (p q : α.large.Path n d),
    x = α.large.ofLevel n (StringGraph.string p q)} = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨n, y, rfl⟩ := α.large.exists_ofLevel x
  rw [← StringGraph.sum_smul_string y]
  simp only [map_sum, map_smul]
  exact Submodule.sum_mem _ fun d _ => Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun q _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, d, p, q, rfl⟩)

/-- The large string algebra contains the matrix algebras of the large strings of each length. -/
theorem exists_injective_level (n : ℕ) :
    ∃ f : α.large.Level n →⋆ₐ[ℂ] α.largeAlg, Function.Injective f :=
  ⟨α.large.ofLevel n, α.large.injective_ofLevel n⟩

/-- The amplitudes between paths with one edge that leave `⋆` by the same edge are the values of the
connection. -/
theorem amp_one {a b : V} {c d : W} (s : K.Start a) (k : Fin (K.graph.adj a b)) (m : α.Edge a c)
    (n : α.Edge b d) (l : Fin (L.graph.adj c d)) :
    α.amp 1 d (.snoc ⟨c, l⟩ (.start ⟨a, s, m⟩)) ⟨b, .snoc ⟨a, k⟩ (.start s), n⟩ =
      α.value k m n l := by
  classical
  change ∑ m' : α.Edge a c, (if (⟨a, .start s, m'⟩ : Σ b, K.Path 0 b × α.Edge b c) =
    ⟨a, .start s, m⟩ then (1 : ℂ) else 0) * α.value k m' n l = _
  rw [Finset.sum_eq_single m, if_pos rfl, one_mul]
  · exact fun m' _ h => by rw [if_neg fun e => h (by simpa using e), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The amplitude of two paths that leave `⋆` by different edges is zero. -/
theorem amp_one_of_ne {a b : V} {c d : W} {s t : K.Start a} (h : s ≠ t) (k : Fin (K.graph.adj a b))
    (m : α.Edge a c) (n : α.Edge b d) (l : Fin (L.graph.adj c d)) :
    α.amp 1 d (.snoc ⟨c, l⟩ (.start ⟨a, s, m⟩)) ⟨b, .snoc ⟨a, k⟩ (.start t), n⟩ = 0 := by
  classical
  change ∑ m' : α.Edge a c, (if (⟨a, .start t, m'⟩ : Σ b, K.Path 0 b × α.Edge b c) =
    ⟨a, .start s, m⟩ then (1 : ℂ) else 0) * α.value k m' n l = _
  refine Finset.sum_eq_zero fun m' _ => ?_
  rw [if_neg fun e => h.symm ?_, zero_mul]
  have e1 := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj e).2)).1
  exact StringGraph.Path.start.inj e1

/-- The amplitudes form a unitary matrix. -/
theorem amp_mul_conjTranspose (n : ℕ) (d : W) : α.amp n d * (α.amp n d)ᴴ = 1 :=
  (α.isRectUnitary_amp n d).mul_conjTranspose

theorem conjTranspose_mul_amp (n : ℕ) (d : W) : (α.amp n d)ᴴ * α.amp n d = 1 :=
  (α.isRectUnitary_amp n d).conjTranspose_mul

end Published2.Paragroup.BiunitaryConnection.AlgebraSanity
