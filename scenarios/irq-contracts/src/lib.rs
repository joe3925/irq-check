#![no_std]

#[cfg_attr(irq_check, irq::irq_false(unsafe))]
pub fn outside_irq() -> bool { core::hint::black_box(true) }
