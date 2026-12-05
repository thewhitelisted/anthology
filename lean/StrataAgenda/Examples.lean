import StrataAgenda.Spec

namespace StrataAgenda.Examples

open Strata StrataAgenda

def d (y m dd : Int) : Date := ⟨y, m, dd⟩

def mk (path offset : Nat) (prio : Priority) (sched due : Option Date) : Task :=
  ⟨⟨path, offset⟩, .open_, prio, sched, due, none, false⟩

def dec5 : Date := d 2026 12 5

def overMed : Task := mk 1 0 .med none (some (d 2026 12 3))
def overHighB : Task := mk 2 10 .high none (some (d 2026 12 3))
def overHighC : Task := mk 2 20 .high none (some (d 2026 12 3))
def rolled : Task := mk 1 10 .none_ (some (d 2026 12 2)) none
def schedToday : Task := mk 1 20 .none_ (some dec5) none
def schedTodayTie : Task := mk 2 30 .none_ (some dec5) none
def dueToday : Task := mk 1 30 .low none (some dec5)
def upHigh : Task := mk 1 40 .high (some (d 2026 12 8)) (some (d 2026 12 10))
def upDeferredPastDue : Task := mk 1 50 .med (some (d 2026 12 6)) (some dec5)
def inboxFlagged : Task := { mk 1 60 .none_ none none with flagged := true }
def inboxPlain : Task := mk 2 40 .none_ none none
def doneTask : Task := { mk 1 70 .none_ none (some (d 2026 12 1)) with status := .done }
def cancelledTask : Task := { mk 2 50 .none_ none none with status := .cancelled }
def weekly : Task := { mk 1 80 .none_ (some dec5) none with rule := some (.every ⟨1, .week⟩) }
def nearMax : Task :=
  { mk 2 60 .none_ (some (d 9999 12 30)) (some (d 9999 12 31)) with rule := some (.every ⟨1, .day⟩) }

def flaggedUp : Task := { upHigh with flagged := true }
def highToday : Task := mk 2 70 .high (some dec5) none
def schedEarlyDueLater : Task := mk 2 80 .none_ (some (d 2026 12 1)) (some dec5)

def vault : List Task :=
  [overMed, overHighB, overHighC, rolled, schedToday, schedTodayTie, dueToday, upHigh,
    upDeferredPastDue, inboxFlagged, inboxPlain, doneTask, cancelledTask, weekly, nearMax]

def rolledEdited : Task := { rolled with prio := .high }

def fileOneAfterEdit : List Task :=
  [overMed, rolledEdited, dueToday, upHigh, upDeferredPastDue, inboxFlagged, doneTask, weekly]

def scenario : List Op :=
  [.date (d 2026 12 3),
   .date (d 2026 12 9),
   .file 1 fileOneAfterEdit,
   .date dec5,
   .act weekly.loc .done true,
   .date (d 2026 12 12),
   .act upHigh.loc .cancel false,
   .act nearMax.loc .done true,
   .act rolledEdited.loc (.defer (d 2026 12 20)) true,
   .date (d 2026 11 30)]

end StrataAgenda.Examples
