import Corner.Main

/-! Additional exact claims illustrated on pages 1, 4, 5, and 8.
These examples are consequences or illustrations, never inputs to Theorem 1. -/
namespace Corner
open Ant Quarter

attribute [local irreducible] seed lap S D dots V A B record

/-- The cell immediately below the marker in Figure 1 is initially black.
The marked square is white as stated. The physical offset is (0,−1). -/
theorem south_neighbor : (-8,39) ∈ S 0 ∧ (0,-1) ∈ seed ∧ (-8,40) ∉ S 0 := by
  have h : (-8,39) ∈ S 0 := by
    rw [actual_color,first_colors.1]
    decide +kernel
  exact ⟨h,(mem_S 0 _).mp h,fun e => marked_start.2.2.1 ((mem_S 0 _).mp e)⟩

/-- The two adjacent halves of the zoom on page 4 use the same four
columns from the old board. The same calculation holds for rows. -/
theorem twice_four :
    ([-4,-3,-2,-1,0,1,2,3] : List Int).map shrink = [-2,-1,0,1,-2,-1,0,1] :=
  by decide +kernel

private theorem south_begin (k : Nat) :
    beginRun sw k = ((-27-2*(k:Int),-33-2*(k:Int)),(0,-1)) := by
  induction k with
  | zero => exact beginnings.2.1
  | succ k ih =>
    rw [begin_shift,ih]
    simp only [slide,plus,shift,Prod.mk.injEq,eq_self_iff_true,and_true]
    constructor <;> omega

private theorem south_step (k i : Nat) :
    stop (beginRun sw k) (copies V i) =
      ((-27-2*(k:Int)+4*(i:Int),-33-2*(k:Int)),(0,-1)) := by
  induction i with
  | zero => simpa [copies,stop] using south_begin k
  | succ i ih =>
    rw [copies,stop_join,single,stop_slide,ih]
    simp only [slide,plus,along,Prod.mk.injEq,eq_self_iff_true,and_true]
    omega

def southTime (k i : Nat) := clock k + (958+32*k+32*i)
def southPoint (k i : Nat) : Cell := (-27-2*(k:Int)+4*(i:Int),-33-2*(k:Int))

/-- At the very first turn of connector i on the south side, this is the
actual pre-turn pose, for every valid copy on every lap. -/
theorem south_start (k i : Nat) (h : i < 9+k) :
    pose (run seed (southTime k i)) = (southPoint k i,(0,-1)) := by
  let u := (side nw k ++ B) ++ copies V i
  let tail := (copies V (9+k-i) ++ side se k) ++ side ne k
  have plen : u.length = 958+32*k+32*i := by
    have h0 : side nw k = B ++ copies V (11+k) := rfl
    simp only [u,h0,List.length_append,span,lengths_letters.1]
    omega
  have part : lap k = u ++ tail := by
    have s : side sw k = B ++ (copies V i ++ copies V (9+k-i)) := by
      rw [← split_run,show i+(9+k-i) = 9+k by omega]
      rfl
    rw [four_sides,s]
    simp only [u,tail,List.append_assoc]
  have inside : u.length < (lap k).length := by rw [plen,duration]; omega
  rw [southTime,← plen,(walk k u.length inside).1,part,List.take_left]
  rw [show u = (side nw k ++ B) ++ copies V i from rfl,stop_join,stop_join,side_end]
  exact south_step k i

def southRow (k : Nat) := (List.range (9+k)).map (southPoint k)

/-- Each of the plotted points comes directly from the ant's run. -/
theorem source_row (k : Nat) :
    ((List.range (9+k)).map fun i => (pose (run seed (southTime k i))).1) = southRow k := by
  apply List.map_congr_left
  intro i h
  rw [south_start k i (List.mem_range.mp h)]

/-- The displayed 9 and 10 columns in the order in which the ant enters them.
The entire list of partners is the first row with just the entry at column 1
duplicated. These are both copies of the full square, including its row. -/
theorem two_rows :
    (southRow 0).map Prod.fst = [-27,-23,-19,-15,-11,-7,-3,1,5] ∧
    (southRow 1).map Prod.fst = [-29,-25,-21,-17,-13,-9,-5,-1,3,7] ∧
    (southRow 1).map f = (southRow 0).take 8 ++ [(1,-33)] ++ (southRow 0).drop 8 ∧
    f (-1,-35) = (1,-33) ∧ f (3,-35) = (1,-33) := by decide +kernel

/-- Figure 5 tracks an actual member of D and exactly its first four partners. -/
theorem four_arrows :
    (-27,37) ∈ D ∧
    trail 4 (-27,37) = [(-25,35),(-23,33),(-21,31),(-19,29)] ∧
    ∀ z ∈ trail 4 (-27,37), z ∈ dots ∧ T 0 z = [] := by
  have h : (-27,37) ∈ D := by
    rw [diamonds,actual_color,actual_color,first_colors.1,first_colors.2]
    decide +kernel
  refine ⟨h,by decide +kernel,?_⟩
  intro z hz
  obtain ⟨i,_,eq⟩ := (on_trail _ _ _).mp hz
  have m := (exact_dots z).mpr ⟨_,h,i,eq⟩
  exact ⟨m,dots_missed_zero z m⟩

#print axioms south_neighbor
#print axioms twice_four
#print axioms south_start
#print axioms source_row
#print axioms two_rows
#print axioms four_arrows
end Corner
