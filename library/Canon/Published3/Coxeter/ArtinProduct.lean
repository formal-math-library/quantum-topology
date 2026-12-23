/-
The factors of the Artin group of a reducible Coxeter matrix.
-/
import Canon.Lemmas.Coxeter.ArtinTits

/-!
# The factors of an Artin group

The Coxeter graph of a Coxeter matrix `M` joins two indices `s` and `t` when `M s t` is not `2`.
The Artin group of `M`, `CoxeterMatrix.BraidGroup`, is the direct product of those of the connected
components of the graph.

* `Published3.Coxeter.artinProjection M T hT`: the projection onto the factor of a set `T` of
  indices that is a union of components.
-/

namespace Published3.Coxeter

open CoxeterMatrix

variable {B : Type*}

open Classical in
/-- The **projection of an Artin group onto a factor**.  Let `T` be a union of connected components
of the Coxeter graph of `M`: the entries `M s t` with `s` in `T` and `t` outside are `2`.  The Artin
group of `M` is then the direct product of the Artin group of the part of `M` on `T` and that of the
other part, and this is the projection onto the first: it sends the generator `σ_s` to `σ_s` for `s`
in `T`, and to `1` for the other indices.

See more: paris-braid-groups-artin p.13 -/
noncomputable def artinProjection (M : CoxeterMatrix B) (T : Set B)
    (hT : ∀ s ∈ T, ∀ t ∉ T, M s t = 2) : M.BraidGroup →* (M.restrict T).BraidGroup :=
  BraidGroup.lift (fun s => if h : s ∈ T then (M.restrict T).braidGenerator ⟨s, h⟩ else 1)
    fun i j => by
      simp only [CoxeterSystem.braidWord, prod_map_alternatingWord, M.symmetric j i]
      by_cases hi : i ∈ T <;> by_cases hj : j ∈ T
      · have h := (M.restrict T).braidGenerator_braidWord ⟨i, hi⟩ ⟨j, hj⟩
        simp only [CoxeterSystem.braidWord, prod_map_alternatingWord,
          (M.restrict T).symmetric ⟨j, hj⟩ ⟨i, hi⟩] at h
        simp only [dif_pos hi, dif_pos hj]
        exact h
      · simp [hi, hj, hT i hi j hj]
      · simp [hi, hj, (M.symmetric j i).symm.trans (hT j hj i hi)]
      · simp [hi, hj]

end Published3.Coxeter
