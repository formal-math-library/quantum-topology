import Canon.Cluster.Scattering.ClassicalConsistent
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# The piecewise linear map between the scattering diagrams of neighbouring seeds

The scattering diagrams of a seed and of its mutation in the direction `k` are related by a
piecewise linear map `T_k` of the space that contains them.  It is linear on each of the two half
spaces with boundary `e k = 0`.

## Main definitions

* `Published3.Cluster.linearMutation d B k s`: the linear maps `T_{k,+}` and `T_{k,-}`.
* `Published3.Cluster.piecewiseMutation d B k`: the piecewise linear map `T_k`.
-/

noncomputable section

namespace Published3.Cluster

open _root_.Cluster

variable {ι : Type*} [Fintype ι] {ex : Finset ι}

/-- The linear maps `T_{k,+}` and `T_{k,-}` of `M_ℝ` for the direction `k` of a seed with the
multipliers `d`: the first one is `m ↦ m + ⟨d_k e_k, m⟩ v_k` with `v_k = p*(e k)`, the second one
is the identity.  They are the restrictions of `T_k` to the half spaces `⟨e k, m⟩ ≥ 0` and
`⟨e k, m⟩ ≤ 0`.

See more: ghkk-canonical-bases-cluster p.29
Convention: the coordinates of `Cluster.Wall` for `D = multiplierLcm d`, in which `⟨d_k e_k, m⟩ = d k * m k / D` and `v_k` is the column `k` of `B`; any `B` and `d` are allowed. -/
def linearMutation (d : ι → ℕ+) (B : Matrix ι ex ℤ) (k : ex) (s : ℤˣ) : (ι → ℝ) →ₗ[ℝ] ι → ℝ :=
  if s = 1 then
    LinearMap.transvection (((d k : ℕ) / multiplierLcm d : ℝ) • LinearMap.proj (k : ι))
      fun i => (B i k : ℝ)
  else LinearMap.id

/-- The piecewise linear map `T_k` of `M_ℝ` for the direction `k` of a seed with the multipliers
`d`: it sends `m` to `m + ⟨d_k e_k, m⟩ v_k`, where `v_k = p*(e k)`, if `⟨e k, m⟩ ≥ 0`, and to `m`
if `⟨e k, m⟩ ≤ 0`.

See more: ghkk-canonical-bases-cluster p.29
Convention: coordinates as for `linearMutation`; the map is given on all of `M_ℝ`, and it preserves the lattice `M°`. -/
def piecewiseMutation (d : ι → ℕ+) (B : Matrix ι ex ℤ) (k : ex) (m : ι → ℝ) : ι → ℝ :=
  if 0 ≤ m k then linearMutation d B k 1 m else linearMutation d B k (-1) m

end Published3.Cluster
