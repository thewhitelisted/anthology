use std::sync::atomic::{AtomicU8, Ordering};

const OPEN: u8 = 0;
const ENTERED: u8 = 1;
const ABANDONED: u8 = 2;

#[derive(Debug, Default)]
pub struct CommitGate(AtomicU8);

impl CommitGate {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn enter(&self) -> bool {
        self.claim(ENTERED)
    }

    pub fn abandon(&self) -> bool {
        self.claim(ABANDONED)
    }

    fn claim(&self, wanted: u8) -> bool {
        match self
            .0
            .compare_exchange(OPEN, wanted, Ordering::SeqCst, Ordering::SeqCst)
        {
            Ok(_) => true,
            Err(current) => current == wanted,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_commit_and_giving_up_exclude_each_other() {
        let committed = CommitGate::new();
        assert!(committed.enter());
        assert!(!committed.abandon());
        assert!(committed.enter());
        let abandoned = CommitGate::new();
        assert!(abandoned.abandon());
        assert!(!abandoned.enter());
        assert!(abandoned.abandon());
    }
}
